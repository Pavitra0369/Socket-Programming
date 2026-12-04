#define _POSIX_C_SOURCE 200809L

#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <pthread.h>
#include <signal.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

#define MAX_PEERS 20
#define NAME_SIZE 50
#define IP_SIZE 64
#define LINE_SIZE 4096
#define MESSAGE_SIZE 3000
#define RESOURCE_FILE "shared_resource.txt"
#define RA_TIMEOUT_SECONDS 50
#define RA_DEMO_DELAY_SECONDS 15

typedef struct { int sock, port, active; char name[NAME_SIZE], ip[IP_SIZE]; } Peer;
typedef struct { int active, port; unsigned long long id; char name[NAME_SIZE]; } Deferred;
typedef struct { int port, count, interval; char message[MESSAGE_SIZE]; } AutoJob;
typedef enum { RELEASED, WANTED, HELD } RAState;

/* ---------- Globals ---------- */

static Peer peers[MAX_PEERS];
static pthread_mutex_t peers_mutex = PTHREAD_MUTEX_INITIALIZER;
static char my_name[NAME_SIZE];
static int my_port, server_fd = -1;
static volatile sig_atomic_t shutting_down = 0;

static int lamport_clock = 0;
static pthread_mutex_t clock_mutex = PTHREAD_MUTEX_INITIALIZER;

static RAState ra_state = RELEASED;
static int my_request_ts = 0, expected_replies = 0, received_replies = 0;
static unsigned long long my_request_id = 0, request_sequence = 0;

static int reply_ports[MAX_PEERS], reply_received[MAX_PEERS];
static Deferred deferred[MAX_PEERS];

static pthread_mutex_t ra_mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t ra_cond = PTHREAD_COND_INITIALIZER;
static struct timespec cs_start, request_start;
static pthread_mutex_t print_mutex = PTHREAD_MUTEX_INITIALIZER;

/* ---------- Helpers ---------- */

static void safe_print(const char *fmt, ...) {
    va_list ap;
    pthread_mutex_lock(&print_mutex);
    va_start(ap, fmt);
    vprintf(fmt, ap);
    va_end(ap);
    fflush(stdout);
    pthread_mutex_unlock(&print_mutex);
}

// This function checks whether a given port number is valid.
static bool valid_port(int port) { return port >= 1 && port <= 65535; }

// String to long integer conversion
static bool parse_long(const char *s, long lo, long hi, long *out) {
    char *end = NULL;
    long v = strtol(s, &end, 10);
    if (!end || *end != '\0' || v < lo || v > hi) return false;
    *out = v;
    return true;
}

static void now_text(char *buf, size_t size) {
    time_t now = time(NULL);
    struct tm tm_now;
    if (!localtime_r(&now, &tm_now) || strftime(buf, size, "%H:%M:%S", &tm_now) == 0)
        snprintf(buf, size, "unknown time");
}

static double elapsed(struct timespec a, struct timespec b) {
    return (double)(b.tv_sec - a.tv_sec) + (double)(b.tv_nsec - a.tv_nsec) / 1e9;
}

/* ---------- Lamport clock ---------- */

static int clock_update(int received) {
    int value;
    pthread_mutex_lock(&clock_mutex);
    if (received > lamport_clock) lamport_clock = received;
    value = ++lamport_clock;
    pthread_mutex_unlock(&clock_mutex);
    return value;
}

static int next_timestamp(void) { return clock_update(0); }

static int get_clock(void) {
    int value;
    pthread_mutex_lock(&clock_mutex);
    value = lamport_clock;
    pthread_mutex_unlock(&clock_mutex);
    return value;
}

/* ---------- Socket I/O ---------- */

static int send_all(int sock, const char *data, size_t len) {
    size_t sent = 0;
    while (sent < len) {
        ssize_t n = send(sock, data + sent, len - sent, MSG_NOSIGNAL);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return -1;
        sent += (size_t)n;
    }
    return 0;
}

static int send_line(int sock, const char *line) {
    size_t len = strlen(line);
    if (len == 0 || line[len - 1] != '\n') return -1;
    return send_all(sock, line, len);
}

/* Returns length, 0 on close, -2 if the line was too long. */
static int recv_line(int sock, char *buf, size_t cap) {
    size_t used = 0;
    int too_long = 0;
    for (;;) {
        char ch;
        ssize_t n = recv(sock, &ch, 1, 0);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) {
            if (used == 0) return (int)n;
            break;
        }
        if (ch == '\n') break;
        if (ch == '\r') continue;
        if (used + 1 < cap) buf[used++] = ch;
        else too_long = 1;
    }
    buf[used] = '\0';
    return too_long ? -2 : (int)used;
}

/* ---------- Peer table ---------- */

static int find_peer_locked(int port) {
    for (int i = 0; i < MAX_PEERS; ++i)
        if (peers[i].active && peers[i].port == port) return i;
    return -1;
}

static int add_peer(int sock, const char *name, const char *ip, int port) {
    int slot = -1;
    pthread_mutex_lock(&peers_mutex);
    if (find_peer_locked(port) >= 0) {
        pthread_mutex_unlock(&peers_mutex);
        return -1;
    }
    for (int i = 0; i < MAX_PEERS; ++i) {
        if (!peers[i].active) { slot = i; break; }
    }
    if (slot < 0) {
        pthread_mutex_unlock(&peers_mutex);
        return -1;
    }
    peers[slot] = (Peer){ .sock = sock, .port = port, .active = 1 };
    snprintf(peers[slot].name, NAME_SIZE, "%s", name);
    snprintf(peers[slot].ip, IP_SIZE, "%s", ip);
    pthread_mutex_unlock(&peers_mutex);
    safe_print("\n[CONNECTED] %s (%s:%d)\n", name, ip, port);
    return 0;
}

static int send_to_port(int port, const char *line) {
    int result = -1;
    pthread_mutex_lock(&peers_mutex);
    int idx = find_peer_locked(port);
    if (idx >= 0) result = send_line(peers[idx].sock, line);
    pthread_mutex_unlock(&peers_mutex);
    return result;
}

static void remove_peer(int sock) {
    pthread_mutex_lock(&peers_mutex);
    for (int i = 0; i < MAX_PEERS; ++i) {
        if (peers[i].active && peers[i].sock == sock) {
            safe_print("\n[DISCONNECTED] %s:%d\n", peers[i].name, peers[i].port);
            peers[i].active = 0;
            peers[i].sock = -1;
            close(sock);
            break;
        }
    }
    pthread_mutex_unlock(&peers_mutex);
}

static bool identity_for_socket(int sock, char *name, size_t name_size, int *port) {
    bool found = false;
    pthread_mutex_lock(&peers_mutex);
    for (int i = 0; i < MAX_PEERS; ++i) {
        if (peers[i].active && peers[i].sock == sock) {
            snprintf(name, name_size, "%s", peers[i].name);
            *port = peers[i].port;
            found = true;
            break;
        }
    }
    pthread_mutex_unlock(&peers_mutex);
    return found;
}

/* ---------- Protocol framing: TYPE|NAME|PORT|TS|PAYLOAD\n ---------- */

static int format_frame(char *line, size_t size, const char *type, int ts, const char *payload) {
    int n = snprintf(line, size, "%s|%s|%d|%d|%s\n", type, my_name, my_port, ts, payload);
    return (n < 0 || (size_t)n >= size) ? -1 : 0;
}

static int send_frame(int port, const char *type, int ts, const char *payload) {
    char line[LINE_SIZE];
    if (format_frame(line, sizeof line, type, ts, payload) < 0) return -1;
    return send_to_port(port, line);
}

static int send_id_frame(int port, const char *type, unsigned long long id) {
    char payload[32];
    snprintf(payload, sizeof payload, "%llu", id);
    return send_frame(port, type, next_timestamp(), payload);
}

/* ---------- Ricart-Agrawala helpers ---------- */

static const char *ra_state_name(RAState s) {
    static const char *names[] = { "RELEASED", "WANTED", "HELD" };
    return names[s];
}

static bool priority_before(int ts1, const char *n1, int p1, int ts2, const char *n2, int p2) {
    if (ts1 != ts2) return ts1 < ts2;
    int c = strcmp(n1, n2);
    if (c != 0) return c < 0;
    return p1 < p2;
}

static bool defer_locked(const char *name, int port, unsigned long long id) {
    for (int i = 0; i < MAX_PEERS; ++i)
        if (deferred[i].active && deferred[i].port == port && deferred[i].id == id) return true;
    for (int i = 0; i < MAX_PEERS; ++i) {
        if (!deferred[i].active) {
            deferred[i].active = 1;
            deferred[i].port = port;
            deferred[i].id = id;
            snprintf(deferred[i].name, NAME_SIZE, "%s", name);
            return true;
        }
    }
    return false;
}

static void cancel_deferred_locked(int port, unsigned long long id) {
    for (int i = 0; i < MAX_PEERS; ++i)
        if (deferred[i].active && deferred[i].port == port && deferred[i].id == id)
            deferred[i].active = 0;
}

static void flush_deferred(void) {
    Deferred pending[MAX_PEERS];
    int count = 0;

    pthread_mutex_lock(&ra_mutex);
    for (int i = 0; i < MAX_PEERS; ++i) {
        if (deferred[i].active) {
            pending[count++] = deferred[i];
            deferred[i].active = 0;
        }
    }
    pthread_mutex_unlock(&ra_mutex);

    for (int i = 0; i < count; ++i) {
        safe_print("[RA] Sending deferred REPLY to %s:%d.\n", pending[i].name, pending[i].port);
        if (send_id_frame(pending[i].port, "RA_REPLY", pending[i].id) < 0) {
            safe_print("[RA] Could not send deferred REPLY to %s:%d\n", pending[i].name, pending[i].port);
        } else {
            char t[32];
            now_text(t, sizeof t);
            safe_print("[TIME] %s sent REPLY to %s at %s.\n", my_name, pending[i].name, t);
        }
    }
}

/* ---------- Critical section ---------- */

static int request_critical_section(void) {
    Peer snapshot[MAX_PEERS];
    int count = 0, send_failed = 0;
    struct timespec wait_start, wait_end, deadline;
    char request_time[32], payload[32];

    clock_gettime(CLOCK_MONOTONIC, &wait_start);
    now_text(request_time, sizeof request_time);

    pthread_mutex_lock(&peers_mutex);
    for (int i = 0; i < MAX_PEERS; ++i)
        if (peers[i].active) snapshot[count++] = peers[i];
    pthread_mutex_unlock(&peers_mutex);

    pthread_mutex_lock(&ra_mutex);
    if (ra_state != RELEASED) {
        pthread_mutex_unlock(&ra_mutex);
        safe_print("[RA] A critical-section request is already active.\n");
        return -1;
    }
    ra_state = WANTED;
    clock_gettime(CLOCK_MONOTONIC, &request_start);
    my_request_ts = next_timestamp();
    my_request_id = ((unsigned long long)(unsigned int)my_port << 32) |
                    (++request_sequence & 0xffffffffULL);
    expected_replies = count;
    received_replies = 0;
    for (int i = 0; i < count; ++i) {
        reply_ports[i] = snapshot[i].port;
        reply_received[i] = 0;
    }
    pthread_mutex_unlock(&ra_mutex);

    safe_print("\n[RA] STATE: RELEASED -> WANTED.\n");
    safe_print("[TIME] %s requested the resource at %s.\n", my_name, request_time);
    safe_print("[RA] Request ts=%d; waiting for %d REPLY message(s).\n", my_request_ts, count);

    snprintf(payload, sizeof payload, "%llu", my_request_id);
    for (int i = 0; i < count; ++i) {
        if (send_frame(snapshot[i].port, "RA_REQUEST", my_request_ts, payload) < 0) {
            safe_print("[RA] REQUEST send failed to %s:%d\n", snapshot[i].name, snapshot[i].port);
            send_failed = 1;
        } else {
            safe_print("[RA] REQUEST sent to %s:%d.\n", snapshot[i].name, snapshot[i].port);
        }
    }
    safe_print(count > 0 ? "[RA] WAITING for replies...\n"
                         : "[RA] No connected peers; no replies required.\n");

    clock_gettime(CLOCK_REALTIME, &deadline);
    deadline.tv_sec += RA_TIMEOUT_SECONDS;

    pthread_mutex_lock(&ra_mutex);
    while (!send_failed && received_replies < expected_replies) {
        if (pthread_cond_timedwait(&ra_cond, &ra_mutex, &deadline) == ETIMEDOUT) break;
    }

    if (send_failed || received_replies < expected_replies) {
        unsigned long long failed_id = my_request_id;
        char abort_time[32];
        clock_gettime(CLOCK_MONOTONIC, &wait_end);
        double waited = elapsed(wait_start, wait_end);
        now_text(abort_time, sizeof abort_time);
        ra_state = RELEASED;
        pthread_mutex_unlock(&ra_mutex);

        safe_print("[TIME] %s stopped waiting at %s; waited %.2f seconds.\n",
                   my_name, abort_time, waited);
        safe_print("[RA] STATE: WANTED -> RELEASED (aborted).\n");

        for (int i = 0; i < count; ++i)
            send_id_frame(snapshot[i].port, "RA_CANCEL", failed_id);
        flush_deferred();

        if (send_failed)
            safe_print("[RA] Request ABORTED: a REQUEST could not be sent. No access granted.\n");
        else
            safe_print("[RA] Request TIMED OUT after %.2f seconds. No access granted.\n", waited);
        safe_print("[FINAL] %s: ABORTED.\n", my_name);
        return -1;
    }

    ra_state = HELD;
    clock_gettime(CLOCK_MONOTONIC, &cs_start);
    pthread_mutex_unlock(&ra_mutex);

    clock_gettime(CLOCK_MONOTONIC, &wait_end);
    char permission_time[32];
    now_text(permission_time, sizeof permission_time);
    safe_print("[RA] All %d REPLY message(s) received.\n", count);
    safe_print("[TIME] %s received permission at %s after %.2f seconds.\n",
               my_name, permission_time, elapsed(wait_start, wait_end));
    safe_print("[RA] STATE: WANTED -> HELD. [RESOURCE] %s is using the resource for %d seconds.\n",
               my_name, RA_DEMO_DELAY_SECONDS);
    return 0;
}

static void release_critical_section(void) {
    pthread_mutex_lock(&ra_mutex);
    if (ra_state != HELD) {
        pthread_mutex_unlock(&ra_mutex);
        return;
    }
    ra_state = RELEASED;
    pthread_mutex_unlock(&ra_mutex);

    char t[32];
    now_text(t, sizeof t);
    safe_print("[TIME] %s released the Critical Section at %s.\n", my_name, t);
    safe_print("[RA] STATE: HELD -> RELEASED.\n");
    flush_deferred();
}

/* ---------- Incoming messages ---------- */

static void handle_line(int sock, char *line) {
    char *save = NULL;
    char *type = strtok_r(line, "|", &save);
    char *sender = strtok_r(NULL, "|", &save);
    char *port_text = strtok_r(NULL, "|", &save);
    char *ts_text = strtok_r(NULL, "|", &save);
    char *payload = strtok_r(NULL, "", &save);

    if (!type || !sender || !port_text || !ts_text) return;
    if (!payload) payload = "";

    long sport, ts;
    if (!parse_long(port_text, 1, 65535, &sport) ||
        !parse_long(ts_text, 0, 2147483000L, &ts))
        return;

    int sender_port = (int)sport, msg_ts = (int)ts;

    /* Verify the sender matches the registered identity for this socket */
    char reg_name[NAME_SIZE];
    int reg_port = 0;
    if (!identity_for_socket(sock, reg_name, sizeof reg_name, &reg_port) ||
        reg_port != sender_port || strcmp(reg_name, sender) != 0)
        return;

    clock_update(msg_ts);

    if (strcmp(type, "CHAT") == 0) {
        safe_print("\n[%s:%d] %s\nYou (%d): ", sender, sender_port, payload, my_port);
        return;
    }

    if (strcmp(type, "RA_REQUEST") == 0) {
        char *end = NULL;
        unsigned long long id = strtoull(payload, &end, 10);
        if (!end || *end != '\0' || id == 0) return;

        char arrival[32];
        struct timespec arrival_mono;
        now_text(arrival, sizeof arrival);
        clock_gettime(CLOCK_MONOTONIC, &arrival_mono);

        pthread_mutex_lock(&ra_mutex);
        RAState state = ra_state;
        bool held = (state == HELD);
        double into_cs = held ? elapsed(cs_start, arrival_mono) : 0.0;
        bool defer = held || (state == WANTED &&
                              priority_before(my_request_ts, my_name, my_port,
                                              msg_ts, sender, sender_port));
        bool stored = defer && defer_locked(sender, sender_port, id);
        pthread_mutex_unlock(&ra_mutex);

        if (defer) {
            safe_print("[RA] REQUEST received from %s at %s.\n", sender, arrival);
            if (held)
                safe_print("[TIME] %s's request arrived %.2f seconds after %s entered the Critical Section.\n",
                           sender, into_cs, my_name);
            if (!stored)
                safe_print("[RA] Deferred queue full; cannot process request from %s:%d.\n",
                           sender, sender_port);
            else
                safe_print("[RA] Received REQUEST from %s:%d (ts=%d); my state=%s.\n"
                           "[RA] DEFERRING REPLY until I release the critical section.\n",
                           sender, sender_port, msg_ts, ra_state_name(state));
        } else {
            safe_print("[RA] Received REQUEST from %s:%d (ts=%d); sending REPLY now.\n",
                       sender, sender_port, msg_ts);
            if (send_id_frame(sender_port, "RA_REPLY", id) == 0) {
                char t[32];
                now_text(t, sizeof t);
                safe_print("[RA] REPLY sent to %s:%d.\n", sender, sender_port);
                safe_print("[TIME] %s sent REPLY to %s at %s.\n", my_name, sender, t);
            } else {
                safe_print("[RA] Failed to reply to %s:%d.\n", sender, sender_port);
            }
        }
        return;
    }

    if (strcmp(type, "RA_REPLY") == 0) {
        char *end = NULL;
        unsigned long long id = strtoull(payload, &end, 10);
        if (!end || *end != '\0' || id == 0) return;

        char arrival[32];
        struct timespec arrival_mono;
        now_text(arrival, sizeof arrival);
        clock_gettime(CLOCK_MONOTONIC, &arrival_mono);

        bool valid = false;
        int got = 0, expected = 0;
        double waited = 0.0;

        pthread_mutex_lock(&ra_mutex);
        if (ra_state == WANTED && id == my_request_id) {
            for (int i = 0; i < expected_replies; ++i) {
                if (reply_ports[i] == sender_port && !reply_received[i]) {
                    reply_received[i] = 1;
                    ++received_replies;
                    valid = true;
                    waited = elapsed(request_start, arrival_mono);
                    got = received_replies;
                    expected = expected_replies;
                    if (received_replies >= expected_replies)
                        pthread_cond_signal(&ra_cond);
                    break;
                }
            }
        }
        pthread_mutex_unlock(&ra_mutex);

        if (valid)
            safe_print("[RA] REPLY received from %s at %s; permission granted after %.2f seconds.\n"
                       "[RA] REPLY count: %d/%d.\n",
                       sender, arrival, waited, got, expected);
        return;
    }

    if (strcmp(type, "RA_CANCEL") == 0) {
        char *end = NULL;
        unsigned long long id = strtoull(payload, &end, 10);
        if (!end || *end != '\0') return;

        pthread_mutex_lock(&ra_mutex);
        cancel_deferred_locked(sender_port, id);
        pthread_mutex_unlock(&ra_mutex);
    }
}

/* ---------- Threads ---------- */

static void *receiver_thread(void *arg) {
    int sock = *(int *)arg;
    free(arg);

    char line[LINE_SIZE];
    for (;;) {
        int n = recv_line(sock, line, sizeof line);
        if (n == -2) {
            safe_print("[WARN] Oversized network line discarded.\n");
            continue;
        }
        if (n <= 0) break;
        handle_line(sock, line);
    }
    remove_peer(sock);
    return NULL;
}

static int start_receiver(int sock) {
    int *arg = malloc(sizeof *arg);
    if (!arg) return -1;
    *arg = sock;
    
    // ------------------ Receiver Thread ----------------------
    pthread_t thread;
    if (pthread_create(&thread, NULL, receiver_thread, arg) != 0) {
        free(arg);
        return -1;
    }
    pthread_detach(thread);
    return 0;
}

static void *accept_connections(void *arg) {
    int listen_fd = *(int *)arg;

    while (!shutting_down) {
        struct sockaddr_in remote;
        socklen_t remote_len = sizeof remote;
        int sock = accept(listen_fd, (struct sockaddr *)&remote, &remote_len);
        if (sock < 0) {
            if (shutting_down) break;
            continue;
        }

        struct timeval timeout = {5, 0};
        setsockopt(sock, SOL_SOCKET, SO_RCVTIMEO, &timeout, sizeof timeout);
        setsockopt(sock, SOL_SOCKET, SO_SNDTIMEO, &timeout, sizeof timeout);

        char line[256], name[NAME_SIZE], ip[IP_SIZE];
        int port = 0;
        int n = recv_line(sock, line, sizeof line);

        if (n <= 0 || sscanf(line, "HELLO|%49[^|]|%d", name, &port) != 2 ||
            !valid_port(port) || strcmp(name, my_name) == 0 || port >= my_port) {
            close(sock);
            continue;
        }

        inet_ntop(AF_INET, &remote.sin_addr, ip, sizeof ip);

        char hello[128];
        snprintf(hello, sizeof hello, "HELLO|%s|%d\n", my_name, my_port);

        struct timeval none = {0, 0};
        setsockopt(sock, SOL_SOCKET, SO_RCVTIMEO, &none, sizeof none);

        if (send_line(sock, hello) < 0 || add_peer(sock, name, ip, port) < 0) {
            close(sock);
            continue;
        }
        if (start_receiver(sock) < 0) remove_peer(sock);
    }
    return NULL;
}

/* ---------- Outgoing connection ---------- */

static void connect_peer(const char *ip, int port) {
    if (!valid_port(port) || port == my_port) {
        safe_print("[ERROR] Invalid or self port.\n");
        return;
    }
    if (my_port > port) {
        safe_print("[INFO] The peer with the lower port must run /connect.\n");
        return;
    }

    int sock = socket(AF_INET, SOCK_STREAM, 0);
    if (sock < 0) {
        perror("socket");
        return;
    }

    struct sockaddr_in addr = {0};
    addr.sin_family = AF_INET;
    addr.sin_port = htons((unsigned short)port);

    if (inet_pton(AF_INET, ip, &addr.sin_addr) != 1) {
        safe_print("[ERROR] Invalid IPv4 address.\n");
        close(sock);
        return;
    }

    struct timeval send_timeout = {5, 0};
    setsockopt(sock, SOL_SOCKET, SO_SNDTIMEO, &send_timeout, sizeof send_timeout);

    if (connect(sock, (struct sockaddr *)&addr, sizeof addr) < 0) {
        perror("connect");
        close(sock);
        return;
    }

    char hello[128];
    snprintf(hello, sizeof hello, "HELLO|%s|%d\n", my_name, my_port);
    if (send_line(sock, hello) < 0) {
        close(sock);
        return;
    }

    char line[256], peer_name[NAME_SIZE];
    int peer_port = 0;
    if (recv_line(sock, line, sizeof line) <= 0 ||
        sscanf(line, "HELLO|%49[^|]|%d", peer_name, &peer_port) != 2 ||
        !valid_port(peer_port)) {
        safe_print("[ERROR] Invalid peer handshake.\n");
        close(sock);
        return;
    }

    if (add_peer(sock, peer_name, ip, peer_port) < 0) {
        safe_print("[INFO] Peer already connected or peer table is full.\n");
        close(sock);
        return;
    }
    if (start_receiver(sock) < 0) remove_peer(sock);
}

/* ---------- User commands ---------- */

static void show_status(void) {
    pthread_mutex_lock(&ra_mutex);
    RAState s = ra_state;
    int r = received_replies, e = expected_replies;
    pthread_mutex_unlock(&ra_mutex);

    safe_print("[STATUS] Peer %d | RA state: %s | Replies: %d/%d | Lamport clock: %d\n",
               my_port, ra_state_name(s), r, e, get_clock());
}

static void show_peers(void) {
    int count = 0;
    pthread_mutex_lock(&peers_mutex);
    safe_print("\n========== CONNECTED PEERS ==========\n");
    for (int i = 0; i < MAX_PEERS; ++i) {
        if (peers[i].active) {
            safe_print("%s | %s | port %d\n", peers[i].name, peers[i].ip, peers[i].port);
            ++count;
        }
    }
    if (count == 0) safe_print("No peers connected.\n");
    pthread_mutex_unlock(&peers_mutex);
}

static void broadcast_message(const char *message) {
    char line[LINE_SIZE];
    if (format_frame(line, sizeof line, "CHAT", next_timestamp(), message) < 0) {
        safe_print("[ERROR] Message is too long.\n");
        return;
    }

    pthread_mutex_lock(&peers_mutex);
    for (int i = 0; i < MAX_PEERS; ++i) {
        if (peers[i].active && send_line(peers[i].sock, line) < 0)
            safe_print("[WARN] Send failed to %s:%d\n", peers[i].name, peers[i].port);
    }
    pthread_mutex_unlock(&peers_mutex);
}

static void private_message(int port, const char *message) {
    if (send_frame(port, "CHAT", next_timestamp(), message) < 0)
        safe_print("[ERROR] Port %d is not connected or send failed.\n", port);
}

static void *automatic_sender(void *arg) {
    AutoJob *job = arg;
    for (int i = 0; i < job->count && !shutting_down; ++i) {
        private_message(job->port, job->message);
        if (i + 1 < job->count) sleep((unsigned int)job->interval);
    }
    safe_print("\n[INFO] Automatic messages completed.\n");
    free(job);
    return NULL;
}

static void start_auto(char *args) {
    AutoJob *job = calloc(1, sizeof *job);
    if (!job) {
        safe_print("Memory allocation failed.\n");
        return;
    }

    int consumed = 0;
    if (sscanf(args, "%d %d %d %n", &job->port, &job->count, &job->interval, &consumed) != 3 ||
        consumed <= 0 || !valid_port(job->port) ||
        job->count < 1 || job->count > 1000 || job->interval < 0 ||
        (size_t)snprintf(job->message, sizeof job->message, "%s", args + consumed) >= sizeof job->message ||
        job->message[0] == '\0') {
        safe_print("Usage: /auto PORT COUNT INTERVAL MESSAGE\n");
        free(job);
        return;
    }

    // ---------------- Automatic Send Msg --------------------
    pthread_t thread;
    if (pthread_create(&thread, NULL, automatic_sender, job) == 0) {
        pthread_detach(thread);
    } else {
        safe_print("Could not create automatic-message thread.\n");
        free(job);
    }
}

static void handle_msg(char *args) {
    char *save = NULL;
    char *port_text = strtok_r(args, " ", &save);
    char *message = strtok_r(NULL, "", &save);

    if (!port_text || !message) {
        safe_print("Usage: /msg PORT MESSAGE\n");
        return;
    }
    long port;
    if (parse_long(port_text, 1, 65535, &port))
        private_message((int)port, message);
    else
        safe_print("Invalid destination port.\n");
}

static void access_shared_resource(const char *text) {
    struct timespec use_start, use_end;
    char t[32];

    if (request_critical_section() < 0) return;

    clock_gettime(CLOCK_MONOTONIC, &use_start);
    now_text(t, sizeof t);
    safe_print("[TIME] %s ENTERED the critical section at %s.\n", my_name, t);
    safe_print("[DEMO] Holding the critical section for %d seconds.\n", RA_DEMO_DELAY_SECONDS);
    sleep(RA_DEMO_DELAY_SECONDS);

    safe_print("[RESOURCE] %s is writing to %s.\n", my_name, RESOURCE_FILE);
    bool failed = false;
    FILE *file = fopen(RESOURCE_FILE, "a");
    if (!file) {
        perror("fopen shared resource");
        failed = true;
    } else {
        if (fprintf(file, "%s (port %d): %s\n", my_name, my_port, text) < 0) failed = true;
        if (fclose(file) != 0) failed = true;
    }

    if (failed)
        safe_print("[ERROR] %s could not write to the resource.\n", my_name);
    else
        safe_print("[RESOURCE] %s appended to %s.\n", my_name, RESOURCE_FILE);

    clock_gettime(CLOCK_MONOTONIC, &use_end);
    now_text(t, sizeof t);
    safe_print("[TIME] %s EXITED the critical section at %s after %.2f seconds.\n",
               my_name, t, elapsed(use_start, use_end));

    release_critical_section();

    if (failed)
        safe_print("[FINAL] %s: COMPLETED, but RESOURCE WRITE FAILED.\n", my_name);
    else
        safe_print("[FINAL] %s: COMPLETED successfully.\n", my_name);
}

/* ---------- Shutdown ---------- */

static void handle_signal(int signal_number) {
    (void)signal_number;
    shutting_down = 1;
    if (server_fd >= 0) close(server_fd);
}

/* ---------- Main ---------- */

int main(int argc, char *argv[]) {
    if (argc != 2) {
        fprintf(stderr, "Usage: %s PORT\n", argv[0]);
        return 1;
    }

    long port;
    if (!parse_long(argv[1], 1, 65535, &port)) {
        fprintf(stderr, "Invalid port. Use a value from 1 to 65535.\n");
        return 1;
    }
    my_port = (int)port;

    signal(SIGPIPE, SIG_IGN);
    signal(SIGINT, handle_signal);
    signal(SIGTERM, handle_signal);

    safe_print("Enter your name (no spaces): ");
    if (!fgets(my_name, sizeof my_name, stdin)) return 1;
    my_name[strcspn(my_name, "\n")] = '\0';

    if (my_name[0] == '\0' || strchr(my_name, '|')) {
        fprintf(stderr, "Invalid name. Name must be non-empty and cannot contain '|'.\n");
        return 1;
    }

    for (int i = 0; i < MAX_PEERS; ++i) {
        peers[i].active = 0;
        peers[i].sock = -1;
        deferred[i].active = 0;
    }
    
    // ------------------ Socket Create --------------------
    server_fd = socket(AF_INET, SOCK_STREAM, 0);
    if (server_fd < 0) {
        perror("socket");
        return 1;
    }

    int reuse = 1;
    setsockopt(server_fd, SOL_SOCKET, SO_REUSEADDR, &reuse, sizeof reuse);

    struct sockaddr_in addr = {0};
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_ANY);
    addr.sin_port = htons((unsigned short)my_port);
    
    // --------------------- Bind -------------------------
    if (bind(server_fd, (struct sockaddr *)&addr, sizeof addr) < 0) {
        perror("bind");
        close(server_fd);
        return 1;
    }
    
    // -------------------- Listen -------------------------
    if (listen(server_fd, MAX_PEERS) < 0) {
        perror("listen");
        close(server_fd);
        return 1;
    }
    
    
    // ---------------------- Accept Thread ---------------------
    pthread_t accept_thread;
    if (pthread_create(&accept_thread, NULL, accept_connections, &server_fd) != 0) {
        fprintf(stderr, "Could not create accept thread.\n");
        close(server_fd);
        return 1;
    }
    pthread_detach(accept_thread);

    safe_print("\nP2P CHAT + LAMPORT CLOCK + RICART-AGRAWALA\n"
               "User: %s | Port: %d\n"
               "Commands:\n"
               "  /connect IP PORT\n"
               "  /msg PORT MESSAGE\n"
               "  /peers\n"
               "  /auto PORT COUNT INTERVAL MESSAGE\n"
               "  /resource TEXT\n"
               "  /status\n"
               "  /clock\n"
               "  /quit\n\n",
               my_name, my_port);

    char input[LINE_SIZE];
    while (!shutting_down) {
        safe_print("You (%d): ", my_port);
        if (!fgets(input, sizeof input, stdin)) break;
        input[strcspn(input, "\n")] = '\0';

        if (input[0] == '\0') continue;

        if (strcmp(input, "/quit") == 0) break;
        else if (strcmp(input, "/peers") == 0) show_peers();
        else if (strcmp(input, "/status") == 0) show_status();
        else if (strcmp(input, "/clock") == 0)
            safe_print("[CLOCK] Lamport timestamp = %d\n", get_clock());
        else if (strncmp(input, "/connect ", 9) == 0) {
            char ip[IP_SIZE];
            int p;
            if (sscanf(input + 9, "%63s %d", ip, &p) == 2)
                connect_peer(ip, p);
            else
                safe_print("Usage: /connect IP PORT\n");
        }
        else if (strncmp(input, "/msg ", 5) == 0) handle_msg(input + 5);
        else if (strncmp(input, "/auto ", 6) == 0) start_auto(input + 6);
        else if (strncmp(input, "/resource ", 10) == 0) access_shared_resource(input + 10);
        else broadcast_message(input);
    }

    shutting_down = 1;
    if (server_fd >= 0) {
        shutdown(server_fd, SHUT_RDWR);
        close(server_fd);
        server_fd = -1;
    }

    pthread_mutex_lock(&peers_mutex);
    for (int i = 0; i < MAX_PEERS; ++i) {
        if (peers[i].active) {
            shutdown(peers[i].sock, SHUT_RDWR);
            close(peers[i].sock);
            peers[i].active = 0;
        }
    }
    pthread_mutex_unlock(&peers_mutex);

    safe_print("\n[EXIT] %s disconnected.\n", my_name);
    return 0;
}
