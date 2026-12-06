#!/usr/bin/env python3
"""
tsp_simulationen.py – Nachrechnungen zum Forschungsbericht „Euklidisches TSP“
(M.-M. Münch, mit Claude; Abgleich mit dem ChatGPT-Verlauf vom 18.–20. Aug.)

Nur Standardbibliothek (kein numpy nötig). Laufzeit insgesamt etwa eine halbe Minute.
Aufruf:  python3 tsp_simulationen.py

Abschnitte
  1  Münchs Algorithmen (01-iterate, 02-greedy, 03-compare) am Beispiel aus dem Repository
  2  Gegenbeispiel: Greedy (nächster Nachbar) ist nicht exakt – Instanz auf einer Geraden
  3  Fehler in 03-compare-tsp.py und tatsächliche Laufzeit O(n^3)
  4  Held-Karp: exakter Algorithmus in O(n^2 2^n) statt O(n!)
  5  Vakuumierungsalgorithmus (Winkelsortierung um den Sogpunkt):
     exakt bei konvexer Lage, falsch bei zwei Ringen („Christmas ain't Halloween“)
  6  Anzahl Touren (n-1)!/2 und Informationsschranke log2((n-1)!/2) = Theta(n log n)
  7  ChatGPT-Prüfung: Rang der Matching-Kompatibilitätsmatrix über Q und GF(2)
  8  ChatGPT-Prüfung: reguläres k-Eck – Catalan-Zahlen und genau zwei kürzeste Matchings
  9  Der von ChatGPT geplante, aber nie ausgeführte Test: Kann jedes nichtkreuzende
     Randmatching durch eine euklidische Konfiguration optimal werden?
"""
import itertools
import math
import random

# ---------------------------------------------------------------------------
# Hilfsfunktionen
# ---------------------------------------------------------------------------


def tourlaenge(tour, d):
    return sum(d[tour[i]][tour[(i + 1) % len(tour)]] for i in range(len(tour)))


def brute_force(d):
    """Wie 01-iterate-tsp.py: alle (n-1)! Reihenfolgen mit Start 0."""
    n = len(d)
    best, best_tour, schritte = None, None, 0
    for perm in itertools.permutations(range(1, n)):
        tour = (0,) + perm
        L = tourlaenge(tour, d)
        schritte += n
        if best is None or L < best:
            best, best_tour = L, tour
    return best, best_tour, schritte


def greedy(d, start=0):
    """Wie 02-greedy-tsp.py: nächster Nachbar."""
    n = len(d)
    tour, offen = [start], set(range(n)) - {start}
    while offen:
        cur = tour[-1]
        nxt = min(offen, key=lambda j: d[cur][j])
        tour.append(nxt)
        offen.remove(nxt)
    return tourlaenge(tour, d), tuple(tour)


def compare_original(d):
    """Getreue Nachbildung von 03-compare-tsp.py (inkl. Fehler)."""
    n = len(d)
    iv = n // 2
    cand = sorted(range(1, n), key=lambda j: d[0][j])
    paths = [[0, cand[k]] for k in range(iv)]
    costs = [d[0][cand[k]] for k in range(iv)]
    for _ in range(2, n):
        for p in range(iv):
            route = paths[p]
            opts = [(d[route[-1]][q], q) for q in range(n) if q not in route]
            if opts:
                dist, nxt = min(opts)
                route.append(nxt)
                costs[p] += dist
    for x in range(1, iv):  # FEHLER: Pfad 0 bekommt keinen Rückweg
        costs[x] += d[paths[x][-1]][0]
        paths[x].append(0)
    best = min(
        range(1, iv), key=lambda y: costs[y]
    )  # FEHLER: Pfad 0 wird nie verglichen
    return costs[best], tuple(paths[best])


def compare_korrigiert(d):
    """Korrigierte Fassung: alle n//2 (mind. 1) Startkanten, jede Route wird geschlossen."""
    n = len(d)
    iv = max(1, n // 2)
    cand = sorted(range(1, n), key=lambda j: d[0][j])[:iv]
    best = None
    for c in cand:
        tour, offen = [0, c], set(range(n)) - {0, c}
        while offen:
            cur = tour[-1]
            nxt = min(offen, key=lambda j: d[cur][j])
            tour.append(nxt)
            offen.remove(nxt)
        L = tourlaenge(tour, d)
        if best is None or L < best[0]:
            best = (L, tuple(tour))
    return best


def held_karp(d):
    """Exakter DP-Algorithmus von Held und Karp, O(n^2 2^n)."""
    n = len(d)
    INF = float("inf")
    dp = {(1 << 0 | 1 << j, j): (d[0][j], 0) for j in range(1, n)}
    for size in range(3, n + 1):
        for subset in itertools.combinations(range(1, n), size - 1):
            S = 1
            for j in subset:
                S |= 1 << j
            for j in subset:
                prev = S & ~(1 << j)
                best = (INF, -1)
                for k in subset:
                    if k == j or (prev, k) not in dp:
                        continue
                    c = dp[(prev, k)][0] + d[k][j]
                    if c < best[0]:
                        best = (c, k)
                dp[(S, j)] = best
    full = (1 << n) - 1
    L, last = min((dp[(full, j)][0] + d[j][0], j) for j in range(1, n))
    tour, S, j = [], full, last
    while j != 0:
        tour.append(j)
        S2 = S & ~(1 << j)
        j = dp[(S, j)][1]
        S = S2
    return L, tuple([0] + tour[::-1])


def eukl_matrix(pts):
    return [[math.dist(p, q) for q in pts] for p in pts]


# ---------------------------------------------------------------------------
def abschnitt1():
    print("\n=== 1  Münchs Algorithmen am Beispiel aus dem Repository (5 Häfen) ===")
    namen = ["PAN", "AMS", "CAS", "NYC", "HEL"]
    d = [
        [0, 8943, 8019, 3652, 10545],
        [8943, 0, 2619, 6317, 2078],
        [8019, 2619, 0, 5836, 4939],
        [3652, 6317, 5836, 0, 7825],
        [10545, 2078, 4939, 7825, 0],
    ]
    bf, bt, s = brute_force(d)
    g, gt = greedy(d)
    co, ct = compare_original(d)
    ck, ckt = compare_korrigiert(d)
    print(
        f"01 Brute Force : {bf} km  {' '.join(namen[i] for i in bt)}  ({s} Schritte = 4!*5)"
    )
    print(
        f"02 Greedy      : {g} km  {' '.join(namen[i] for i in gt)}  (+{100*(g-bf)/bf:.2f} %)"
    )
    print(f"03 Compare orig: {co} km  {' '.join(namen[i] for i in ct)}")
    print(f"03 Compare korr: {ck} km  {' '.join(namen[i] for i in ckt)}")
    hk, _ = held_karp(d)
    print(f"Held-Karp      : {hk} km (Kontrolle)")


def abschnitt2():
    print(
        "\n=== 2  Greedy ist nicht exakt: Städte auf einer Geraden bei x = 0, 1, -2, 5 ==="
    )
    xs = [0, 1, -2, 5]
    d = [[abs(a - b) for b in xs] for a in xs]
    g, gt = greedy(d)
    bf, bt, _ = brute_force(d)
    print(f"Greedy: Länge {g}, Reihenfolge {[xs[i] for i in gt]}")
    print(
        f"Optimum: Länge {bf}, Reihenfolge {[xs[i] for i in bt]}  (= 2*(max-min) = {2*(max(xs)-min(xs))})"
    )


def abschnitt3():
    print("\n=== 3  03-compare-tsp.py: Fehler und Laufzeit ===")
    random.seed(1)
    schlechter = 0
    for _ in range(500):
        pts = [(random.random(), random.random()) for _ in range(8)]
        d = eukl_matrix(pts)
        if compare_original(d)[0] > compare_korrigiert(d)[0] + 1e-12:
            schlechter += 1
    print(
        f"Originalfassung liefert in {schlechter}/500 Zufallsinstanzen (n=8) ein schlechteres Ergebnis als die korrigierte,"
    )
    print(
        "weil der Pfad über die nächstgelegene Stadt (Index 0) nie geschlossen und nie verglichen wird."
    )
    for n in (2, 3):
        try:
            compare_original([[0] * n for _ in range(n)])
            print(f"n={n}: läuft")
        except ValueError as e:
            print(f"n={n}: Absturz ({e.__class__.__name__}: min() einer leeren Folge)")
    print("Laufzeit: n//2 Greedy-Läufe zu je O(n^2) Schritten = O(n^3), nicht O(n^2).")
    random.seed(2)
    abw = []
    for _ in range(200):
        pts = [(random.random(), random.random()) for _ in range(9)]
        d = eukl_matrix(pts)
        opt = held_karp(d)[0]
        abw.append((greedy(d)[0] / opt - 1, compare_korrigiert(d)[0] / opt - 1))
    print(
        f"Mittlere Abweichung vom Optimum (200 Zufallsinstanzen, n=9): Greedy {100*sum(a for a,_ in abw)/200:.1f} %, "
        f"Compare (korrigiert) {100*sum(b for _,b in abw)/200:.1f} %; exakt getroffen: "
        f"Greedy {sum(a < 1e-9 for a,_ in abw)}, Compare {sum(b < 1e-9 for _,b in abw)}"
    )


def abschnitt4():
    print(
        "\n=== 4  Brute Force O(n!) gegen Held-Karp O(n^2 2^n): Zahl der Grundschritte ==="
    )
    for n in (5, 10, 15, 20, 25):
        bf = math.factorial(n - 1) * n
        hk = n * n * 2**n
        print(f"n={n:2d}: Brute Force {bf:.3e}   Held-Karp {hk:.3e}")


def abschnitt5():
    print("\n=== 5  Vakuumierungsalgorithmus = Winkelsortierung um den Sogpunkt ===")

    def vakuum(pts, sog):
        idx = sorted(
            range(len(pts)),
            key=lambda i: math.atan2(pts[i][1] - sog[1], pts[i][0] - sog[0]),
        )
        return tourlaenge(idx, eukl_matrix(pts)), idx

    random.seed(3)
    ok = 0
    for _ in range(100):
        n = 9
        winkel = sorted(random.uniform(0, 2 * math.pi) for _ in range(n))
        pts = [
            (math.cos(w) * (2 + random.random() * 0.0), math.sin(w)) for w in winkel
        ]  # Ellipse: konvexe Lage
        sog = (0.0, 0.0)
        if abs(vakuum(pts, sog)[0] - held_karp(eukl_matrix(pts))[0]) < 1e-9:
            ok += 1
    print(
        f"Konvexe Lage (9 Punkte auf einer Ellipse, 100 Instanzen): Vakuum = Optimum in {ok}/100 Fällen"
    )
    # Falsifikation: zwei Ringe zu je 6 Punkten (12 Knoten, „rubinförmig“, zweireihig)
    print("Zwei Ringe zu je 6 Punkten (außen r=3), Sogpunkt im Zentrum:")
    for r_in, versatz, streck in (
        (1.0, 0.0, 1.0),
        (1.0, 0.0, 1.5),
        (0.5, 0.0, 1.0),
        (2.0, 0.0, 1.0),
        (2.0, math.pi / 6, 1.0),
    ):
        pts = [
            (
                3 * streck * math.cos(2 * math.pi * j / 6),
                3 * math.sin(2 * math.pi * j / 6),
            )
            for j in range(6)
        ]
        pts += [
            (
                r_in * streck * math.cos(2 * math.pi * j / 6 + versatz),
                r_in * math.sin(2 * math.pi * j / 6 + versatz),
            )
            for j in range(6)
        ]
        v, _ = vakuum(pts, (0.0, 0.0))
        opt, _ = held_karp(eukl_matrix(pts))
        print(
            f"  innen r={r_in}, Versatz {math.degrees(versatz):4.0f}°, Streckung x{streck}: "
            f"Vakuum (Sternform) {v:7.3f}  Optimum {opt:7.3f}  (+{100*(v/opt-1):4.1f} %)"
        )


def abschnitt6():
    print("\n=== 6  Touranzahl und Informationsschranke ===")
    for n in (5, 10, 20, 50, 100):
        N = math.factorial(n - 1) // 2
        print(
            f"n={n:3d}: (n-1)!/2 = {N:.3e}   log2 = {math.log2(N):8.1f}   n*log2(n) = {n*math.log2(n):8.1f}"
        )


def matchings(punkte):
    if not punkte:
        yield []
        return
    a = punkte[0]
    for i in range(1, len(punkte)):
        b = punkte[i]
        rest = punkte[1:i] + punkte[i + 1 :]
        for m in matchings(rest):
            yield [(a, b)] + m


def ein_kreis(M1, M2, k):
    nb = {v: [] for v in range(k)}
    for a, b in M1 + M2:
        nb[a].append(b)
        nb[b].append(a)
    seen, cur, prev = {0}, 0, None
    while True:
        cands = [w for w in nb[cur] if w != prev] or nb[cur]
        nxt = cands[0]
        if nxt == 0:
            break
        if nxt in seen:
            return False
        seen.add(nxt)
        prev, cur = cur, nxt
    return len(seen) == k


def rang_gf2(zeilen):
    basis = {}
    for z in zeilen:
        v = int("".join(map(str, z)), 2)
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                break
    return len(basis)


def rang_mod_p(matrix, p):
    """Rang einer ganzzahligen Matrix über dem Körper Z/pZ (Gauß-Elimination, exakt)."""
    M = [[x % p for x in z] for z in matrix]
    r, rows, cols = 0, len(M), len(M[0])
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c]), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        zr = [(x * inv) % p for x in M[r][c:]]
        M[r][c:] = zr
        for i in range(r + 1, rows):
            f = M[i][c]
            if f:
                M[i][c:] = [(x - f * y) % p for x, y in zip(M[i][c:], zr)]
        r += 1
        if r == rows:
            break
    return r


def rang_q(matrix):
    """Rang über Q, exakt und ohne numpy.

    Für jede Primzahl p gilt rang_p(A) <= rang_Q(A) <= min(Zeilen, Spalten).
    Erreicht rang_p die obere Schranke, ist der Rang über Q damit exakt bewiesen.
    Sonst wird der größere Wert zweier großer Primzahlen ausgegeben; er stimmt
    bis auf endlich viele Ausnahmeprimzahlen mit dem Rang über Q überein.
    """
    voll = min(len(matrix), len(matrix[0]))
    r = rang_mod_p(matrix, 2_147_483_647)
    if r < voll:
        r = max(r, rang_mod_p(matrix, 1_000_000_007))
    return r


def kreuzt(m):
    for (a, b), (c, d) in itertools.combinations(m, 2):
        a, b = sorted((a, b))
        c, d = sorted((c, d))
        if a < c < b < d or c < a < d < b:
            return True
    return False


def abschnitt7():
    print("\n=== 7  ChatGPT-Prüfung: Rang der Matching-Kompatibilitätsmatrix A_k ===")
    print(
        "A_k(M, M') = 1, falls M ∪ M' genau einen Hamiltonkreis auf k Randpunkten bildet"
    )
    for k in (2, 4, 6, 8, 10):
        Ms = list(matchings(list(range(k))))
        A = [[1 if ein_kreis(M1, M2, k) else 0 for M2 in Ms] for M1 in Ms]
        nk = [M for M in Ms if not kreuzt(M)]
        Anc = [[1 if ein_kreis(M1, M2, k) else 0 for M2 in nk] for M1 in nk]
        print(
            f"k={k:2d}: Matchings {len(Ms):4d}  rang_Q {rang_q(A):4d}  rang_GF2 {rang_gf2(A):3d} (2^(k/2-1) = {2**(k//2-1)})"
            f" | nichtkreuzend {len(nk):3d}  rang_Q {rang_q(Anc):3d}  rang_GF2 {rang_gf2(Anc):3d}"
        )


def abschnitt8():
    print("\n=== 8  ChatGPT-Prüfung: reguläres k-Eck ===")
    for k in (4, 6, 8, 10, 12):
        pts = [
            (math.cos(2 * math.pi * j / k), math.sin(2 * math.pi * j / k))
            for j in range(k)
        ]
        nk = [M for M in matchings(list(range(k))) if not kreuzt(M)]
        L = [sum(math.dist(pts[a], pts[b]) for a, b in M) for M in nk]
        m = min(L)
        print(
            f"k={k:2d}: nichtkreuzend {len(nk):4d} (Catalan)  kürzestes {m:.6f} = k*sin(pi/k) = {k*math.sin(math.pi/k):.6f}"
            f"  Anzahl kürzester {sum(abs(x-m) < 1e-9 for x in L)}"
        )


def abschnitt9():
    print(
        "\n=== 9  Nicht ausgeführter ChatGPT-Test: Wird jedes nichtkreuzende Randmatching optimal? ==="
    )
    print(
        "Konstruktion: k Randpunkte auf der x-Achse (Separator). Für jedes Paar (a,b) des Matchings M"
    )
    print(
        "liegen m Punkte auf einem Bogen oberhalb („Korridor“). Exakt gelöst mit Held-Karp."
    )
    print(
        "Gezählt: Matchings M, deren Korridore die optimale Tour vollständig durchläuft (Tour induziert M)."
    )
    for k, m in ((4, 2), (6, 1), (8, 1)):
        nk = [M for M in matchings(list(range(k))) if not kreuzt(M)]
        erfolg = 0
        for M in nk:
            ok_M = False
            for hoehe in (0.35, 0.6, 1.0):
                pts = [(float(i), 0.0) for i in range(k)]
                pfade = []
                for a, b in M:
                    a, b = sorted((a, b))
                    mitte, r = (a + b) / 2, (b - a) / 2
                    kette = [a]
                    for t in range(1, m + 1):
                        phi = math.pi * (1 - t / (m + 1))
                        pts.append(
                            (mitte + r * math.cos(phi), hoehe * r * math.sin(phi))
                        )
                        kette.append(len(pts) - 1)
                    kette.append(b)
                    pfade.append(kette)
                L, tour = held_karp(eukl_matrix(pts))
                kanten = {
                    frozenset((tour[i], tour[(i + 1) % len(tour)]))
                    for i in range(len(tour))
                }
                if all(
                    frozenset((p[i], p[i + 1])) in kanten
                    for p in pfade
                    for i in range(len(p) - 1)
                ):
                    ok_M = True
                    break
            erfolg += ok_M
        print(
            f"k={k}: nichtkreuzende Matchings C_(k/2) = {len(nk):2d}; durch eine dieser Konfigurationen realisiert: {erfolg}"
        )
    print(
        "Ergebnis: Diese einfache Korridor-Konstruktion realisiert jeweils nur ein Matching. Der Test ist damit"
    )
    print(
        "NICHT entschieden – es fehlt eine Konstruktion, die jedes Matching erzwingt (z. B. sehr dichte Punktketten,"
    )
    print(
        "die für Held-Karp zu groß sind). Die abstrakte Frage beantwortet die Rangrechnung in Abschnitt 7."
    )


if __name__ == "__main__":
    abschnitt1()
    abschnitt2()
    abschnitt3()
    abschnitt4()
    abschnitt5()
    abschnitt6()
    abschnitt7()
    abschnitt8()
    abschnitt9()
