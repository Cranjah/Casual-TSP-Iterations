#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Offene Forschungsfragen zum euklidischen TSP – Berechnungen zum Forschungsbericht (Fassung 6)
=============================================================================================

Marc-Michel Münch, mit Claude (Anthropic), Dezember 2026.
Nur Python-Standardbibliothek (kein numpy, kein scipy).

Aufruf:
    python3 tsp_forschungsfragen.py            # volle Rechnung wie im Bericht (einige Minuten)
    python3 tsp_forschungsfragen.py --schnell  # kleinere Parameter, unter einer Minute

Abschnitte
  1  Münchs Beispiele (Folien vom 13. und 14.12.2025): Vakuum-Tour, Optimum, Kern
  2  Bester Sogpunkt: exakt über alle Zellen des Geraden-Arrangements
  3  Zufallsinstanzen: Wie oft ist das Vakuum exakt? (prüft den Satz „exakt ⇔ sternförmig“)
  4  Worst-Case-Familien: fester Sogpunkt (Verhältnis ~ n/(2π+2)) und bester Sogpunkt
  5  Münch-Gitterstern: die Instanz des Lean-Beweises `vakuum_nicht_optimal`
  6  Randzustände: Gitterkonstruktion für jedes kreuzungsfreie Matching (k ≤ 14)
  7  Sum of Square Roots: Wie nah kommen √a+√b und √a+√b+√c an eine ganze Zahl?
"""
import itertools
import math
import random
import sys
from decimal import Decimal, getcontext

SCHNELL = "--schnell" in sys.argv
getcontext().prec = 60


# ---------------------------------------------------------------- Grundfunktionen
def abstand(p, q):
    return math.hypot(p[0] - q[0], p[1] - q[1])


def tourlaenge(P, t):
    return sum(abstand(P[t[i]], P[t[(i + 1) % len(t)]]) for i in range(len(t)))


def held_karp(P, verboten=None):
    """Exakte optimale Rundreise (Bellman 1962; Held und Karp 1962), O(n^2 2^n).
    verboten: optional eine Kante (a, b), die nicht benutzt werden darf."""
    n = len(P)
    D = [[abstand(P[i], P[j]) for j in range(n)] for i in range(n)]
    if verboten:
        a, b = verboten
        D[a][b] = D[b][a] = 1e18
    m = n - 1
    N = 1 << m
    INF = float("inf")
    dp = [[INF] * m for _ in range(N)]
    vor = [[-1] * m for _ in range(N)]
    for j in range(m):
        dp[1 << j][j] = D[0][j + 1]
    for S in range(1, N):
        zeile = dp[S]
        for j in range(m):
            v = zeile[j]
            if v == INF:
                continue
            Dj = D[j + 1]
            for k in range(m):
                if S >> k & 1:
                    continue
                w = v + Dj[k + 1]
                T = S | (1 << k)
                if w < dp[T][k]:
                    dp[T][k] = w
                    vor[T][k] = j
    S = N - 1
    j = min(range(m), key=lambda j: dp[S][j] + D[j + 1][0])
    best = dp[S][j] + D[j + 1][0]
    tour = []
    while j >= 0:
        tour.append(j + 1)
        pj = vor[S][j]
        S ^= 1 << j
        j = pj
    return best, [0] + tour[::-1]


def vakuum(P, s):
    """Münchs Vakuumierungsalgorithmus, abstrahiert: Punkte nach dem Winkel um den Sogpunkt s."""
    return sorted(
        range(len(P)), key=lambda i: math.atan2(P[i][1] - s[1], P[i][0] - s[0])
    )


def konvexe_huelle(P):
    pts = sorted(set(map(tuple, P)))
    if len(pts) <= 2:
        return pts

    def kreuz(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    unten, oben = [], []
    for p in pts:
        while len(unten) >= 2 and kreuz(unten[-2], unten[-1], p) <= 0:
            unten.pop()
        unten.append(p)
    for p in reversed(pts):
        while len(oben) >= 2 and kreuz(oben[-2], oben[-1], p) <= 0:
            oben.pop()
        oben.append(p)
    return unten[:-1] + oben[:-1]


def im_inneren(H, s):
    """Liegt s strikt im Inneren des konvexen Polygons H (gegen den Uhrzeigersinn)?"""
    for i in range(len(H)):
        a, b = H[i], H[(i + 1) % len(H)]
        if (b[0] - a[0]) * (s[1] - a[1]) - (b[1] - a[1]) * (s[0] - a[0]) <= 0:
            return False
    return True


def kern_flaeche(P, t):
    """Fläche des Kerns des Polygons t (Schnitt der Halbebenen links jeder Kante).
    Positiv genau dann, wenn das Polygon sternförmig mit nichtleerem offenem Kern ist.
    """
    poly = [P[i] for i in t]
    flaeche2 = sum(
        poly[i][0] * poly[(i + 1) % len(poly)][1]
        - poly[(i + 1) % len(poly)][0] * poly[i][1]
        for i in range(len(poly))
    )
    if flaeche2 < 0:
        poly = poly[::-1]
    xs = [p[0] for p in poly]
    ys = [p[1] for p in poly]
    R = 10 * (max(xs) - min(xs) + max(ys) - min(ys) + 1)
    kern = [
        (min(xs) - R, min(ys) - R),
        (max(xs) + R, min(ys) - R),
        (max(xs) + R, max(ys) + R),
        (min(xs) - R, max(ys) + R),
    ]
    for i in range(len(poly)):
        a, b = poly[i], poly[(i + 1) % len(poly)]

        def seite(x):
            return (b[0] - a[0]) * (x[1] - a[1]) - (b[1] - a[1]) * (x[0] - a[0])

        neu = []
        for j in range(len(kern)):
            u, v = kern[j], kern[(j + 1) % len(kern)]
            su, sv = seite(u), seite(v)
            if su >= 0:
                neu.append(u)
            if (su >= 0) != (sv >= 0):
                f = su / (su - sv)
                neu.append((u[0] + f * (v[0] - u[0]), u[1] + f * (v[1] - u[1])))
        kern = neu
        if len(kern) < 3:
            return 0.0
    return 0.5 * abs(
        sum(
            kern[i][0] * kern[(i + 1) % len(kern)][1]
            - kern[(i + 1) % len(kern)][0] * kern[i][1]
            for i in range(len(kern))
        )
    )


def sogpunkt_kandidaten(P, eps=1e-6):
    """Ein Punkt in jeder Zelle des Arrangements aller Geraden durch je zwei Punkte, dazu ferne
    Punkte. In jeder Zelle ist die Vakuum-Reihenfolge konstant."""
    n = len(P)
    geraden = []
    for i, j in itertools.combinations(range(n), 2):
        dx, dy = P[j][0] - P[i][0], P[j][1] - P[i][1]
        L = math.hypot(dx, dy)
        geraden.append((P[i], (dx / L, dy / L)))
    ecken = [tuple(p) for p in P]
    for (p, d), (q, e) in itertools.combinations(geraden, 2):
        det = -d[0] * e[1] + d[1] * e[0]
        if abs(det) < 1e-12:
            continue
        t = (-(q[0] - p[0]) * e[1] + (q[1] - p[1]) * e[0]) / det
        ecken.append((p[0] + t * d[0], p[1] + t * d[1]))
    xs = [p[0] for p in P]
    ys = [p[1] for p in P]
    skala = max(max(xs) - min(xs), max(ys) - min(ys))
    kand = []
    for v in ecken:
        winkel = set()
        for p, d in geraden:
            if abs((v[0] - p[0]) * d[1] - (v[1] - p[1]) * d[0]) < 1e-7 * skala:
                a = math.atan2(d[1], d[0]) % math.pi
                winkel.add(round(a, 12))
                winkel.add(round(a + math.pi, 12))
        w = sorted(winkel) or [0.0]
        for a, b in zip(w, w[1:] + [w[0] + 2 * math.pi]):
            m = (a + b) / 2
            kand.append(
                (v[0] + eps * skala * math.cos(m), v[1] + eps * skala * math.sin(m))
            )
    cx, cy = sum(xs) / n, sum(ys) / n
    for k in range(72):
        a = 2 * math.pi * k / 72
        kand.append((cx + 1e4 * skala * math.cos(a), cy + 1e4 * skala * math.sin(a)))
    return kand


def bester_sogpunkt(P, nur_huelle=False):
    """Kürzeste Vakuum-Tour über alle Sogpunkte (optional nur Sogpunkte in der konvexen Hülle)."""
    H = konvexe_huelle(P)
    best, best_s, gesehen = float("inf"), None, {}
    for s in sogpunkt_kandidaten(P):
        if nur_huelle and not im_inneren(H, s):
            continue
        t = vakuum(P, s)
        k = t.index(0)
        key = tuple(t[k:] + t[:k])
        key = min(key, (key[0],) + tuple(reversed(key[1:])))
        if key not in gesehen:
            gesehen[key] = tourlaenge(P, t)
        if gesehen[key] < best:
            best, best_s = gesehen[key], s
    return best, best_s, len(gesehen)


def zeige(titel):
    print("\n=== " + titel + " ===")


# ---------------------------------------------------------------- 1 Münchs Beispiele
zeige("1  Münchs Beispiele (Koordinaten aus den Folien, Pixel, y nach oben)")
H0 = 745
M1 = [
    (x, H0 - y)
    for x, y in [(197, 550), (235, 315), (590, 235), (550, 392), (472, 471), (590, 550)]
]
s1 = (393, H0 - 392)
aussen = [(394, 142), (590, 236), (590, 550), (394, 645), (197, 550), (197, 236)]
innen = [(354, 325), (432, 325), (472, 393), (432, 461), (354, 461), (315, 393)]
M2 = [(x, H0 - y) for x, y in aussen + innen]
s2 = (394, H0 - 393)
opt1, t1 = held_karp(M1)
v1 = vakuum(M1, s1)
print(
    f"Beispiel 1 (13.12.2025, 6 Punkte): Vakuum {tourlaenge(M1, v1):.3f}, Optimum {opt1:.3f}"
    f" -> Vakuum exakt: {abs(tourlaenge(M1, v1) - opt1) < 1e-9}; Kernfläche der Optimaltour {kern_flaeche(M1, t1):.0f}"
)
opt2, t2 = held_karp(M2)
v2 = vakuum(M2, s2)
idx = {p: i for i, p in enumerate(aussen + innen)}
gegen = [
    idx[p]
    for p in [
        (394, 142),
        (590, 236),
        (590, 550),
        (394, 645),
        (432, 461),
        (472, 393),
        (432, 325),
        (354, 325),
        (315, 393),
        (354, 461),
        (197, 550),
        (197, 236),
    ]
]
print(
    f"Münch-Stern (14.12.2025, 12 Punkte): Vakuum {tourlaenge(M2, v2):.2f}, Münchs Gegen-Tour "
    f"{tourlaenge(M2, gegen):.2f}, Optimum {opt2:.2f}; Vakuum/Optimum = {tourlaenge(M2, v2) / opt2:.4f}"
)
print("  optimale Reihenfolge (0–5 außen, 6–11 innen):", t2)
zweit = min(held_karp(M2, verboten=(t2[i], t2[(i + 1) % 12]))[0] for i in range(12))
print(
    f"  zweitbeste Tour {zweit:.2f} -> Optimum eindeutig; Kernfläche der Optimaltour {kern_flaeche(M2, t2):.1f}"
)

# ---------------------------------------------------------------- 2 Bester Sogpunkt
zeige("2  Bester Sogpunkt (exakt über alle Zellen des Geraden-Arrangements)")
for name, P, opt in (("Beispiel 1", M1, opt1), ("Münch-Stern", M2, opt2)):
    Lb, sb, anz = bester_sogpunkt(P)
    print(
        f"{name}: kürzeste Vakuum-Tour über alle Sogpunkte {Lb:.2f} (Optimum {opt:.2f}, Verhältnis {Lb / opt:.4f});"
        f" verschiedene Vakuum-Reihenfolgen: {anz}"
    )

# ---------------------------------------------------------------- 3 Zufallsinstanzen
zeige("3  Zufallsinstanzen im Einheitsquadrat")
rng = random.Random(20261205)
print(
    "n  Inst.  exakt(Schwerpunkt)  exakt(bester s in Hülle)  Optimum sternförmig  exakt(bester s beliebig)"
    "  Widersprüche  Ø/max Schwerpunkt  Ø/max bester s"
)
for n in (6, 7, 8, 9, 10):
    R = 40 if SCHNELL else (300 if n <= 9 else 200)
    ex_c = ex_h = ex_b = stern = widerspruch = 0
    rc, rb = [], []
    for _ in range(R):
        P = [(rng.random(), rng.random()) for _ in range(n)]
        opt, t = held_karp(P)
        cx, cy = sum(p[0] for p in P) / n, sum(p[1] for p in P) / n
        Lc = tourlaenge(P, vakuum(P, (cx, cy)))
        Lh = bester_sogpunkt(P, nur_huelle=True)[0]
        Lb = bester_sogpunkt(P)[0]
        st = kern_flaeche(P, t) > 1e-12
        ex_c += Lc < opt + 1e-9
        ex_h += Lh < opt + 1e-9
        ex_b += Lb < opt + 1e-9
        stern += st
        widerspruch += (Lh < opt + 1e-9) != st
        rc.append(Lc / opt)
        rb.append(Lb / opt)
    print(
        f"{n:2d} {R:5d}  {ex_c:12d}  {ex_h:20d}  {stern:19d}  {ex_b:20d}  {widerspruch:11d}"
        f"     {sum(rc) / R:.3f}/{max(rc):.3f}     {sum(rb) / R:.3f}/{max(rb):.3f}"
    )

# ---------------------------------------------------------------- 4 Worst-Case-Familien
zeige("4  Worst-Case-Familien")


def zwei_ringe(m, eps):
    return [
        (math.cos(2 * math.pi * i / m), math.sin(2 * math.pi * i / m)) for i in range(m)
    ] + [
        (
            eps * math.cos(2 * math.pi * i / m + math.pi / m),
            eps * math.sin(2 * math.pi * i / m + math.pi / m),
        )
        for i in range(m)
    ]


def abstecher_obergrenze(P, A, B):
    """Kürzeste Tour der Form: Ring A in Reihenfolge, an einer Stelle Ring B als Abstecher."""
    best = float("inf")
    for i in range(len(A)):
        for j in range(len(B)):
            for b in (B[j:] + B[:j], (B[j:] + B[:j])[::-1]):
                best = min(best, tourlaenge(P, A[: i + 1] + b + A[i + 1 :]))
    return best


print("(a) Sogpunkt fest im Zentrum, zwei verschränkte Ringe (Radius 1 und 0,01):")
for m in (
    (3, 4, 6, 8, 16, 32) if SCHNELL else (3, 4, 5, 6, 7, 8, 12, 16, 24, 32, 48, 64)
):
    P = zwei_ringe(m, 0.01)
    V = tourlaenge(P, vakuum(P, (0.0, 0.0)))
    ob = abstecher_obergrenze(P, list(range(m)), list(range(m, 2 * m)))
    opt = held_karp(P)[0] if 2 * m <= 14 else None
    print(
        f"  n={2 * m:3d}: Vakuum {V:8.3f}, Optimum {('%.3f' % opt) if opt else '  –  '}, Obergrenze {ob:7.3f},"
        f" Verhältnis ≥ {V / ob:6.3f}; n/(2π+2) = {2 * m / (2 * math.pi + 2):6.3f}"
    )


def zwei_mecke(m, D=6.0):
    A = [
        (math.cos(2 * math.pi * i / m + 0.1), math.sin(2 * math.pi * i / m + 0.1))
        for i in range(m)
    ]
    return A + [(x + D, y) for x, y in A]


print("(b) bester Sogpunkt, zwei reguläre m-Ecke (Radius 1, Mittelpunktabstand 6):")
for m in ((3, 4, 5, 6) if SCHNELL else (3, 4, 5, 6, 7, 8, 9, 10)):
    P = zwei_mecke(m)
    Lb, sb, anz = bester_sogpunkt(P)
    ob = abstecher_obergrenze(P, list(range(m)), list(range(m, 2 * m)))
    opt = held_karp(P)[0] if 2 * m <= 16 else None
    print(
        f"  n={2 * m:3d}: bestes Vakuum {Lb:7.3f}, Optimum {('%.3f' % opt) if opt else '  –  '},"
        f" Obergrenze {ob:7.3f}, Verhältnis ≥ {Lb / ob:5.3f} ({anz} Reihenfolgen)"
    )

# ---------------------------------------------------------------- 5 Münch-Gitterstern
zeige("5  Münch-Gitterstern (Instanz des Lean-Satzes vakuum_nicht_optimal)")
R10 = 10
G = [
    (R10, 0),
    (R10, R10),
    (0, R10),
    (-R10, R10),
    (-R10, 0),
    (-R10, -R10),
    (0, -R10),
    (R10, -R10),
] + [(2, 1), (1, 2), (-1, 2), (-2, 1), (-2, -1), (-1, -2), (1, -2), (2, -1)]
VG = vakuum(G, (0.0, 0.0))
optG, tG = held_karp(G)


def cheb(P, t):
    return sum(
        max(
            abs(P[t[i]][0] - P[t[(i + 1) % len(t)]][0]),
            abs(P[t[i]][1] - P[t[(i + 1) % len(t)]][1]),
        )
        for i in range(len(t))
    )


def l1(P, t):
    return sum(
        abs(P[t[i]][0] - P[t[(i + 1) % len(t)]][0])
        + abs(P[t[i]][1] - P[t[(i + 1) % len(t)]][1])
        for i in range(len(t))
    )


print(
    f"Vakuum-Tour {tourlaenge(G, VG):.3f} (Tschebyschow-Untergrenze {cheb(G, VG)}),"
    f" Optimum {optG:.3f} (Manhattan-Obergrenze {l1(G, tG)}), Verhältnis {tourlaenge(G, VG) / optG:.3f}"
)
print("Vakuum-Reihenfolge:", [G[i] for i in VG])
print("Optimaltour:       ", [G[i] for i in tG])

# ---------------------------------------------------------------- 6 Randzustände
zeige("6  Randzustände: jedes kreuzungsfreie Matching als eindeutige Optimaltour")


def kf_matchings(pos):
    if not pos:
        yield []
        return
    a = pos[0]
    for j in range(1, len(pos), 2):
        for innen_ in kf_matchings(pos[1:j]):
            for aussen_ in kf_matchings(pos[j + 1 :]):
                yield [(a, pos[j])] + innen_ + aussen_


def maeander(M, k):
    """Kreuzungsfreies unteres Matching L mit M ∪ L = ein einziger Kreis (Induktionsbeweis)."""
    if k == 2:
        return [(0, 1)]
    i = next(a for a, b in M if b == a + 1)
    alt = [p for p in range(k) if p not in (i, i + 1)]
    nr = {p: r for r, p in enumerate(alt)}
    L0 = maeander([(nr[a], nr[b]) for a, b in M if a != i], k - 2)
    L = [(alt[a], alt[b]) for a, b in L0]
    spann = [(a, b) for a, b in L if a < i and b > i + 1]
    if spann:
        a, b = min(spann, key=lambda e: e[1] - e[0])
        L.remove((a, b))
        L += [(a, i), (i + 1, b)]
    elif any(b < i for a, b in L):
        a, b = max([(a, b) for a, b in L if b < i], key=lambda e: e[1])
        L.remove((a, b))
        L += [(a, i + 1), (b, i)]
    else:
        a, b = min([(a, b) for a, b in L if a > i + 1], key=lambda e: e[0])
        L.remove((a, b))
        L += [(i, b), (a, i + 1)]
    return sorted(tuple(sorted(e)) for e in L)


def kreuzungsfrei(M):
    return not any(
        a < c < b < d or c < a < d < b
        for (a, b), (c, d) in itertools.combinations(M, 2)
    )


def ein_kreis(M, L, k):
    """Bilden die Bögen M (oben) und L (unten) zusammen genau einen Kreis durch alle k Punkte?"""
    kanten = M + L
    inzident = {p: [] for p in range(k)}
    for nr, (a, b) in enumerate(kanten):
        inzident[a].append(nr)
        inzident[b].append(nr)
    gesehen, jetzt, e = {0}, 0, inzident[0][0]
    while True:
        a, b = kanten[e]
        q = b if a == jetzt else a
        if q == 0:
            return len(gesehen) == k
        if q in gesehen:
            return False
        gesehen.add(q)
        e = inzident[q][1] if inzident[q][0] == e else inzident[q][0]
        jetzt = q


def hoehen(M):
    h = {}
    for a, b in sorted(M, key=lambda e: e[1] - e[0]):
        h[(a, b)] = 2 + max([h[e] for e in h if a < e[0] and e[1] < b], default=0)
    return h


def bogen(a, b, h, vz):
    return (
        [(2 * a, vz * y) for y in range(1, h + 1)]
        + [(x, vz * h) for x in range(2 * a + 1, 2 * b)]
        + [(2 * b, vz * y) for y in range(h, 0, -1)]
    )


def gitter_instanz(M, L, k):
    oben, unten = {}, {}
    for (a, b), h in hoehen(M).items():
        oben[a] = (b, bogen(a, b, h, 1))
        oben[b] = (a, bogen(a, b, h, 1)[::-1])
    for (a, b), h in hoehen(L).items():
        unten[a] = (b, bogen(a, b, h, -1))
        unten[b] = (a, bogen(a, b, h, -1)[::-1])
    tour, cur, ob = [], 0, True
    for _ in range(k):
        tour.append((2 * cur, 0))
        nxt, pts = (oben if ob else unten)[cur]
        tour += pts
        cur, ob = nxt, not ob
    return tour


def einheitskreis(T):
    S = set(T)
    if len(S) != len(T):
        return False
    if any(
        (T[i][0] - T[(i + 1) % len(T)][0]) ** 2
        + (T[i][1] - T[(i + 1) % len(T)][1]) ** 2
        != 1
        for i in range(len(T))
    ):
        return False
    return all(
        sum(
            (p[0] + dx, p[1] + dy) in S for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))
        )
        == 2
        for p in T
    )


print(" k  Matchings  Mäander ok  Gitter-Instanz ok  Punkte")
for k in ((2, 4, 6, 8, 10) if SCHNELL else (2, 4, 6, 8, 10, 12, 14)):
    Ms = list(kf_matchings(list(range(k))))
    ok_m = ok_g = 0
    groessen = []
    for M in Ms:
        L = maeander(M, k)
        ok_m += kreuzungsfrei(L) and ein_kreis(M, L, k)
        T = gitter_instanz(M, L, k)
        ok_g += einheitskreis(T)
        groessen.append(len(T))
    print(
        f"{k:2d}  {len(Ms):9d}  {ok_m:10d}  {ok_g:17d}  {min(groessen)}–{max(groessen)}"
    )

# ---------------------------------------------------------------- 7 Sum of Square Roots
zeige("7  Sum of Square Roots: Abstand zur nächsten ganzen Zahl")


def abstand_exakt(terme):
    s = sum(Decimal(t).sqrt() for t in terme)
    return abs(s - s.to_integral_value())


def quadratzahl(x):
    return math.isqrt(x) ** 2 == x


N2 = 3000 if SCHNELL else 20000
N3 = 300 if SCHNELL else 1500
wz = [math.sqrt(i) for i in range(max(N2, N3) + 2)]
quadrat = [quadratzahl(i) for i in range(max(N2, N3) + 2)]
rek2, best = [], 1.0
for b in range(1, N2 + 1):
    # für jede ganze Zahl m liegt das günstigste a bei (m − √b)²; nur Nachbarn prüfen
    for m in range(int(wz[b]) + 1, int(2 * wz[b]) + 2):
        a0 = round((m - wz[b]) ** 2)
        for a in (a0 - 1, a0, a0 + 1):
            if 1 <= a <= b:
                d = abs(wz[a] + wz[b] - m)
                if d < best and not (quadrat[a] and quadrat[b]):
                    ex = float(abstand_exakt([a, b]))
                    if 0 < ex < best:
                        best = ex
                        rek2.append((b, ex, a, b))
rek3, best3 = [], 1.0
for c in range(1, N3 + 1):
    for b in range(1, c + 1):
        sbc = wz[b] + wz[c]
        for m in range(int(sbc) + 1, int(sbc + wz[b]) + 2):
            a0 = round((m - sbc) ** 2)
            for a in (a0 - 1, a0, a0 + 1):
                if 1 <= a <= b:
                    d = abs(wz[a] + sbc - m)
                    if d < best3 + 1e-12 and not (
                        quadrat[a] and quadrat[b] and quadrat[c]
                    ):
                        ex = float(abstand_exakt([a, b, c]))
                        if 0 < ex < best3:
                            best3 = ex
                            rek3.append((c, ex, a, b, c))


def steigung(rek):
    xs = [math.log(r[0]) for r in rek if r[0] >= 50]
    ys = [math.log(r[1]) for r in rek if r[0] >= 50]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum(
        (x - mx) ** 2 for x in xs
    )


print(f"k = 2, a ≤ b ≤ {N2}: letzte Rekorde (N, Abstand, a, b, N^1,5·Abstand):")
for r in rek2[-4:]:
    print(f"   {r[0]:6d}  {r[1]:.3e}  ({r[2]}, {r[3]})  {r[1] * r[0] ** 1.5:.3f}")
print(f"k = 3, a ≤ b ≤ c ≤ {N3}: letzte Rekorde (N, Abstand, a, b, c, N^3,5·Abstand):")
for r in rek3[-5:]:
    print(
        f"   {r[0]:6d}  {r[1]:.3e}  ({r[2]}, {r[3]}, {r[4]})  {r[1] * r[0] ** 3.5:.2f}"
    )
print(
    f"Steigung log(Rekord) gegen log N (N ≥ 50): k = 2: {steigung(rek2):.2f}, k = 3: {steigung(rek3):.2f}"
)
# Gegenprobe zum Lean-Satz zwei_wurzeln_luecke
Npr = 1000 if SCHNELL else 3000
minprod, stelle = float("inf"), None
for b in range(1, Npr + 1):
    for a in range(1, b + 1):
        S = wz[a] + wz[b]
        k = round(S)
        g = abs(S - k)
        if g < 1e-9:
            continue
        pr = g * (S + k) * (2 * wz[a] * wz[b] + abs(a + b - k * k))
        if pr < minprod:
            minprod, stelle = pr, (a, b)
print(
    f"Lean-Satz zwei_wurzeln_luecke, Gegenprobe für a ≤ b ≤ {Npr}: kleinstes Produkt {minprod:.6f} bei {stelle}"
)
for r in rek2[-3:]:
    a, b = r[2], r[3]
    S = math.sqrt(a) + math.sqrt(b)
    k = round(S)
    t = a + b - k * k
    print(
        f"   Rekord ({a}, {b}): 4ab − (a+b−k²)² = {4 * a * b - t * t}, a+b−k² = {t}  (Gleichheit, wenn ±1 und ≤ 0)"
    )
print(
    f"Oliveira e Silva: ‖√11075 + √27187 + √68057‖ = {float(abstand_exakt([11075, 27187, 68057])):.3e}"
)
for kk in (10, 100, 1000):
    d = float(abstand_exakt([(kk - 1) ** 2 + 2, (kk + 1) ** 2 + 2, (2 * kk) ** 2 - 8]))
    print(f"Marshall-Familie k = {kk}: Abstand {d:.3e}, 4/k^5 = {4 / kk ** 5:.3e}")
