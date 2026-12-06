/-
Copyright (c) 2026 Marc-Michel Münch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marc-Michel Münch
-/
import Mathlib

/-!
# TSPcollaboration

Gemeinsame Formalisierung der Ergebnisse zu P vs. NP und dem euklidischen TSP aus drei
Quellen: Marc-Michel Münchs Beweisversuch und Repository `Casual-TSP-Iterations`, der
Untersuchung mit Claude (Anthropic) und dem Verlauf mit ChatGPT (OpenAI, 18.–20. Aug.).
Aufgenommen sind nur Aussagen, die mathematisch korrekt sind; Fehler des Verlaufs werden
in den Kommentaren richtiggestellt.

WICHTIG: Diese Datei beweist NICHT P ≠ NP und NICHT P = NP. Beides ist offen.

* Teil A (Münch): ℵ₀ < 𝔠 < 2^𝔠, |ℝ²| = 𝔠, |𝒫(ℝ² × ℝ²)| = 2^𝔠; für n Städte nur 2^(n²).
* Teil B (Claude, ChatGPT): |(ℝ²)ⁿ| = 𝔠 für n ≥ 1, aber nur abzählbar viele endliche Wörter;
  keine verlustfreie Kodierung reeller Instanzen; Wortanzahlen 2^k und 2^(L+1) − 1.
* Teil C (Claude): „großer Instanzraum ⇒ kein Algorithmus“ ist widerlegt (2-Punkte-TSP).
* Teil D (Claude): Tourlängentest = Sum-of-Square-Roots-Instanz; zwei Wurzeln exakt;
  Präzisionslemma; offene Lücken-Hypothese (nur formuliert). Korrigiert ChatGPTs
  Behauptung, das euklidische TSP mit rationalen Koordinaten liege in NP.
* Teil E (Münch): Brute Force ist korrekt und prüft n! Kandidaten; Greedy ist nicht exakt
  (formales Gegenbeispiel).
* Teil F (ChatGPT, geprüft): Entscheidungsbaum-Schranke |S| ≤ 2^Tiefe; n! ≤ 2^(n·n), also
  nur polynomielle Informationsschranke; jede Tour ist für passende Kosten eindeutig optimal.
* Teil G (Frage 1, Claude): Lückenschranken für eine und zwei Wurzeln, explizit und scharf
  (zwei Wurzeln: Form der Schranke von Angluin und Eisenstat).
* Teil H (Frage 2, Claude): Jedes kreuzungsfreie Randmatching ist eindeutig optimal
  realisierbar (Gitterkonstruktion; Rundreisen auf Gitterpunkten ≥ n, Gleichheit nur mit
  Einheitskanten; Instanzen k = 4, 6 im Kern geprüft).
* Teil I (Frage 3, Münch): Münchs Vakuumierungsalgorithmus; formales Gegenbeispiel
  „Münch-Gitterstern“ (Vakuum-Tour ≥ 136, kürzere Tour ≤ 110).
-/

open Cardinal

namespace TSPcollaboration

/-! ## Teil A – Münchs Beweisversuch: der korrekte mengentheoretische Kern -/

/-- |ℕ| = ℵ₀ < 𝔠 = |ℝ|. -/
theorem aleph0_lt_c : ℵ₀ < 𝔠 := Cardinal.aleph0_lt_continuum

theorem card_R : #ℝ = 𝔠 := Cardinal.mk_real

/-- Die Ebene ℝ² hat ebenfalls nur die Kardinalität 𝔠 (nicht mehr als ℝ). -/
theorem card_R2 : #(ℝ × ℝ) = 𝔠 := by
  simp [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.continuum_mul_self]

/-- Die Potenzmenge der Ebene hat die Kardinalität 2^𝔠. -/
theorem card_potenzmenge_R2 : #(Set (ℝ × ℝ)) = 2 ^ 𝔠 := by
  rw [Cardinal.mk_set, card_R2]

/-- Die Hierarchie aus dem Beweisversuch: ℵ₀ < 𝔠 < 2^𝔠. -/
theorem hierarchie : ℵ₀ < 𝔠 ∧ 𝔠 < 2 ^ 𝔠 :=
  ⟨Cardinal.aleph0_lt_continuum, Cardinal.cantor 𝔠⟩

/-- Münchs Relationenmenge 𝓡 = 𝒫(P × P) für P = ℝ²: Kardinalität 2^𝔠 (korrekt). -/
theorem card_relationen_R2 : #(Set ((ℝ × ℝ) × (ℝ × ℝ))) = 2 ^ 𝔠 := by
  have h : #((ℝ × ℝ) × (ℝ × ℝ)) = 𝔠 := by
    simp [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.continuum_mul_self]
  rw [Cardinal.mk_set, h]

/-- Für eine endliche Stadtmenge mit n Punkten ist 𝒫(P × P) endlich: 2^(n²) Relationen
    (Hinweis aus dem ChatGPT-Verlauf, hier bewiesen). Das Kontinuum entsteht erst, wenn man
    P durch die ganze Ebene ersetzt – dann ist es aber keine TSP-Instanz mehr. -/
theorem relationen_endlich (n : ℕ) :
    Fintype.card (Finset (Fin n × Fin n)) = 2 ^ (n * n) := by
  simp [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin]


/-! ## Teil B – Eingaben sind endliche Wörter (Claude; ChatGPT-Sätze A–C)

In der Komplexitätstheorie ist eine Eingabe ein endliches Wort über einem
endlichen Alphabet (hier {0,1}). Davon gibt es nur abzählbar viele.
-/

abbrev Wort := List Bool

theorem woerter_abzaehlbar : #Wort ≤ ℵ₀ := Cardinal.mk_le_aleph0

/-- Es gibt keine verlustfreie (injektive) Kodierung reeller Zahlen als Eingabewörter. -/
theorem keine_injektive_kodierung_von_R :
    ¬ ∃ f : ℝ → Wort, Function.Injective f := by
  rintro ⟨f, hf⟩
  have h1 : #ℝ ≤ #Wort := Cardinal.mk_le_of_injective hf
  have h2 : #ℝ ≤ ℵ₀ := h1.trans woerter_abzaehlbar
  rw [Cardinal.mk_real] at h2
  exact (not_le.mpr Cardinal.aleph0_lt_continuum) h2

/-- Folglich: TSP-Instanzen mit n ≥ 1 beliebigen reellen Punkten lassen sich
    nicht als Turing-Eingaben kodieren. Das euklidische TSP der Komplexitätstheorie
    verwendet deshalb rationale (bzw. ganzzahlige) Koordinaten. -/
theorem keine_kodierung_reeller_instanzen (n : ℕ) (hn : 0 < n) :
    ¬ ∃ f : (Fin n → ℝ × ℝ) → Wort, Function.Injective f := by
  rintro ⟨f, hf⟩
  let g : ℝ → (Fin n → ℝ × ℝ) := fun x _ => (x, 0)
  have hg : Function.Injective g := by
    intro x y hxy
    have h := congrFun hxy ⟨0, hn⟩
    simpa [g] using h
  exact keine_injektive_kodierung_von_R ⟨f ∘ g, hf.comp hg⟩

/-- Die tatsächlich zulässigen Instanzen (rationale Koordinaten) bilden nur eine
    abzählbare Menge – die Kardinalitätshierarchie über ℵ₀ hinaus kommt gar nicht vor. -/
theorem rationale_instanzen_abzaehlbar (n : ℕ) : #(Fin n → ℚ × ℚ) ≤ ℵ₀ :=
  Cardinal.mk_le_aleph0

/-- ChatGPT, Satz A: Schon für eine feste Zahl n ≥ 1 von Städten gibt es kontinuumsviele
    reelle Instanzen, |(ℝ²)ⁿ| = 𝔠. -/
theorem card_instanzraum (n : ℕ) (hn : 0 < n) : #(Fin n → ℝ × ℝ) = 𝔠 := by
  rw [Cardinal.mk_arrow, card_R2]
  simpa using Cardinal.power_nat_eq Cardinal.aleph0_le_continuum hn

/-- Wörter der festen Länge k über {0,1}: genau 2^k Stück. -/
theorem woerter_fester_laenge (k : ℕ) : Fintype.card (Fin k → Bool) = 2 ^ k := by
  simp

/-- ChatGPT: Wörter der Länge höchstens L über {0,1}: 1 + 2 + … + 2^L = 2^(L+1) − 1.
    Bei jeder Eingabelänge gibt es also nur endlich viele Eingaben. -/
theorem woerter_bis_laenge (L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), 2 ^ k = 2 ^ (L + 1) - 1 := by
  induction L with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h : 0 < 2 ^ (m + 1) := Nat.two_pow_pos (m + 1)
    rw [pow_succ 2 (m + 1)]
    omega


/-! ## Teil C – Das Kardinalitätsprinzip beweist zu viel (Claude)

Der Kern des Beweisversuchs lautet sinngemäß:
  „Der Raum möglicher Instanzen ist mindestens kontinuumsgroß
   ⇒ es gibt keinen (polynomiellen) Lösungsalgorithmus.“
Wir formalisieren die *stärkere* Lesart „⇒ es gibt überhaupt keine Lösungsfunktion“
(Laufzeit spielt im Argument gar keine Rolle) und widerlegen sie mit dem 2-Punkte-TSP.
Da jede schwächere Lesart ebenso nur von der Kardinalität abhängt, trifft
dasselbe Gegenbeispiel jede Variante: das 2-Punkte-TSP ist in konstanter Zeit lösbar.
-/

/-- Ein Problem: Instanzen, Lösungen und eine Korrektheitsrelation. -/
structure Problem where
  Instanz : Type
  Loesung : Type
  korrekt : Instanz → Loesung → Prop

/-- Euklidischer Abstand in ℝ² (Mathlibs `dist` auf ℝ × ℝ ist die Maximumsmetrik). -/
noncomputable def eukl (a b : ℝ × ℝ) : ℝ :=
  Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)

/-- TSP mit genau zwei Punkten: die einzige Rundreise a → b → a hat Länge 2·d(a,b). -/
noncomputable def ZweiPunktTSP : Problem where
  Instanz := (ℝ × ℝ) × (ℝ × ℝ)
  Loesung := ℝ
  korrekt i L := L = 2 * eukl i.1 i.2

/-- Ein „Algorithmus“ mit konstant vielen Rechenschritten. -/
noncomputable def zweiPunktAlgo : ZweiPunktTSP.Instanz → ZweiPunktTSP.Loesung :=
  fun i => 2 * eukl i.1 i.2

/-- Trotzdem ist sein Instanzraum kontinuumsgroß. -/
theorem zweiPunkt_gross : 𝔠 ≤ #ZweiPunktTSP.Instanz := by
  change 𝔠 ≤ #((ℝ × ℝ) × (ℝ × ℝ))
  rw [← Cardinal.mk_real]
  refine Cardinal.mk_le_of_injective
    (f := fun x : ℝ => (((x, 0) : ℝ × ℝ), ((0, 0) : ℝ × ℝ))) ?_
  intro x y h
  simpa using h

/-- Das im Beweisversuch verwendete Schlussprinzip. -/
def Kardinalitaetsprinzip : Prop :=
  ∀ P : Problem, 𝔠 ≤ #P.Instanz →
    ¬ ∃ algo : P.Instanz → P.Loesung, ∀ i, P.korrekt i (algo i)

/-- Hauptsatz: Das Prinzip ist falsch. Kardinalität des Instanzraums
    sagt nichts über die Lösbarkeit oder Laufzeit aus. -/
theorem kardinalitaetsprinzip_falsch : ¬ Kardinalitaetsprinzip := by
  intro h
  exact h ZweiPunktTSP zweiPunkt_gross ⟨zweiPunktAlgo, fun _ => rfl⟩

/-! ## Teil D – Sum of Square Roots und das euklidische TSP (Claude; korrigiert ChatGPTs
„TSP_ℚ ∈ NP“)

Offenes Problem (Garey, Graham, Johnson 1976): Lässt sich
    √a₁ + … + √aₙ ≤ k     (aᵢ, k ganze Zahlen)
in Polynomialzeit (in der Bitlänge der Eingabe) auf einer Turingmaschine entscheiden?

Diese Datei LÖST das Problem NICHT. Sie formalisiert:
  4a – das Problem selbst,
  4b – dass der Längentest des euklidischen TSP mit ganzzahligen Koordinaten
       wörtlich eine SSR-Instanz ist (die Brücke TSP ↔ SSR),
  4c – dass zwei Wurzeln noch exakt mit ganzzahliger Arithmetik entscheidbar sind,
  4d – dass Näherungsrechnung genügt, SOBALD man eine Untergrenze für den Abstand
       |Σ√aᵢ − k| kennt. Genau diese Untergrenze ist die offene Frage.
-/

/-! ### 4a: Das Problem -/

/-- SSR-Entscheidungsproblem: Ist die Summe der Wurzeln höchstens k?
    (Negative Einträge kommen beim TSP nicht vor; `Real.sqrt` setzt sie auf 0.) -/
def SSR (terme : List ℤ) (k : ℤ) : Prop :=
  (terme.map (fun a : ℤ => Real.sqrt (a : ℝ))).sum ≤ (k : ℝ)

/-! ### 4b: Brücke zum euklidischen TSP -/

/-- Quadrierter Abstand zweier Gitterpunkte: immer eine ganze Zahl. -/
def quadAbstand (p q : ℤ × ℤ) : ℤ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Gitterpunkt als Punkt der reellen Ebene. -/
def alsReell (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- Der euklidische Abstand zweier Gitterpunkte ist die Wurzel einer ganzen Zahl. -/
theorem eukl_ganzzahlig (p q : ℤ × ℤ) :
    eukl (alsReell p) (alsReell q) = Real.sqrt ((quadAbstand p q : ℤ) : ℝ) := by
  simp only [eukl, alsReell, quadAbstand, Int.cast_add, Int.cast_pow, Int.cast_sub]

/-- Länge der Rundreise, die die Punkte in der gegebenen Reihenfolge besucht
    und zum Start zurückkehrt. -/
noncomputable def tourLaenge (pts : List (ℤ × ℤ)) : ℝ :=
  (List.zipWith (fun p q => eukl (alsReell p) (alsReell q)) pts (pts.rotate 1)).sum

/-- **Brückensatz.** Zu prüfen, ob eine gegebene Tour höchstens die Länge B hat,
    IST eine SSR-Instanz mit n Termen. Ein NP-Zeuge für das euklidische TSP (die Tour)
    lässt sich also genau dann in Polynomialzeit prüfen, wenn diese SSR-Instanzen
    in Polynomialzeit entscheidbar sind. -/
theorem tourtest_ist_SSR (pts : List (ℤ × ℤ)) (B : ℤ) :
    tourLaenge pts ≤ (B : ℝ) ↔
      SSR (List.zipWith quadAbstand pts (pts.rotate 1)) B := by
  unfold tourLaenge SSR
  rw [List.map_zipWith]
  simp only [eukl_ganzzahlig]

/-! ### 4c: Zwei Wurzeln – noch exakt mit ganzen Zahlen entscheidbar

Zweimaliges Quadrieren beseitigt die Wurzeln. Bei n Termen wächst dieser Trick
auf 2ⁿ Terme an: Das ist der Grund, warum er nicht in Polynomialzeit verallgemeinert. -/

theorem zwei_wurzeln {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) :
    Real.sqrt a + Real.sqrt b ≤ k ↔
      (a + b ≤ k ^ 2 ∧ 4 * a * b ≤ (k ^ 2 - a - b) ^ 2) := by
  have hx : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hy : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
  have hxx : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hyy : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hxy : 0 ≤ Real.sqrt a * Real.sqrt b := mul_nonneg hx hy
  have e1 : (Real.sqrt a + Real.sqrt b) ^ 2
      = a + b + 2 * (Real.sqrt a * Real.sqrt b) := by
    linear_combination hxx + hyy
  have e2 : (2 * (Real.sqrt a * Real.sqrt b)) ^ 2 = 4 * a * b := by
    linear_combination (4 * Real.sqrt b ^ 2) * hxx + (4 * a) * hyy
  constructor
  · intro h
    have h2 : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ k ^ 2 := by nlinarith
    have h3 : 2 * (Real.sqrt a * Real.sqrt b) ≤ k ^ 2 - a - b := by linarith
    refine ⟨by linarith, ?_⟩
    have h4 : (2 * (Real.sqrt a * Real.sqrt b)) ^ 2 ≤ (k ^ 2 - a - b) ^ 2 := by
      nlinarith
    linarith
  · rintro ⟨h1, h2⟩
    have hc : 0 ≤ k ^ 2 - a - b := by linarith
    have h3 : 2 * (Real.sqrt a * Real.sqrt b) ≤ k ^ 2 - a - b := by
      nlinarith
    have h4 : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ k ^ 2 := by linarith
    nlinarith

/-! ### 4d: Präzision genügt – wenn man die Lücke kennt

Rechnet man die Summe S = Σ√aᵢ nur näherungsweise als R aus, so ist der Vergleich
mit k trotzdem korrekt, sobald der Fehler kleiner ist als der Abstand |S − k|.

Daraus folgt: Gäbe es eine Untergrenze |S − k| ≥ 2^(−p(L)) für S ≠ k, mit einem
Polynom p in der Eingabelänge L, dann genügten p(L) + log n Bits je Wurzel, und
SSR läge in P (Wurzeln auf m Bits rechnet das Newton-Verfahren in Polynomialzeit aus).
Bewiesen ist bisher nur eine Untergrenze, für die man exponentiell viele Bits
braucht. Ob es besser geht, ist der Kern des offenen Problems. -/

theorem praezision_genuegt {S R k δ : ℝ} (hR : |R - S| < δ) (hgap : δ ≤ |S - k|) :
    (R ≤ k ↔ S ≤ k) := by
  rw [abs_lt] at hR
  obtain ⟨hR1, hR2⟩ := hR
  constructor
  · intro h
    by_contra hS
    have hS' : k < S := not_le.mp hS
    rw [abs_of_pos (by linarith : 0 < S - k)] at hgap
    linarith
  · intro h
    rcases eq_or_lt_of_le h with heq | hlt
    · subst heq
      simp at hgap
      linarith
    · rw [abs_of_neg (by linarith : S - k < 0)] at hgap
      linarith

/-- Die Lücken-Hypothese, als Aussage formuliert (OFFEN, hier nicht bewiesen):
    Es gibt eine Konstante c, so dass jede Summe von n Wurzeln aus Zahlen ≤ N,
    die nicht gleich k ist, um mindestens 2^(−(n + log₂ N + 2)^c) von k abweicht.
    Mit `praezision_genuegt` folgt aus ihr SSR ∈ P und damit: euklidisches TSP ∈ NP. -/
def LueckenHypothese : Prop :=
  ∃ c : ℕ, ∀ (terme : List ℕ) (k : ℤ) (N : ℕ), (∀ a ∈ terme, a ≤ N) →
    (terme.map (fun a : ℕ => Real.sqrt a)).sum ≠ k →
      (2 : ℝ) ^ (-(((terme.length + Nat.log 2 N + 2) ^ c : ℕ) : ℤ))
        ≤ |(terme.map (fun a : ℕ => Real.sqrt a)).sum - k|

/-! ## Teil E – Münchs Algorithmen (Repository `tspiteration/`)

* `01-iterate-tsp.py` (Brute Force): prüft alle Reihenfolgen. Formal: Unter allen n!
  Permutationen gibt es immer eine kürzeste Rundreise, und es sind genau n! Kandidaten.
* `02-greedy-tsp.py` (nächster Nachbar): schnell, aber nicht exakt. Formal: ein konkretes
  Gegenbeispiel mit vier Städten auf einer Geraden (Greedy 16, Optimum 14).
* `03-compare-tsp.py` (mehrere Greedy-Starts) und der Vakuumierungsalgorithmus werden in
  `tsp-simulationen.py` untersucht (dort auch die gefundenen Programmfehler).
-/

section Algorithmen

/-- Länge der Rundreise, die die Städte in der Reihenfolge σ besucht (Abstände in ℕ,
    wie die Kilometerwerte im Repository). -/
def tourLaengeP {n : ℕ} (d : Fin n → Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, d (σ i) (σ (finRotate n i))

/-- Brute Force ist korrekt: Es gibt stets eine Reihenfolge, die nicht länger ist als jede
    andere. -/
theorem bruteforce_findet_optimum (n : ℕ) (d : Fin n → Fin n → ℕ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ τ : Equiv.Perm (Fin n),
      tourLaengeP d σ ≤ tourLaengeP d τ := by
  obtain ⟨σ, -, hσ⟩ :=
    Finset.exists_min_image Finset.univ (tourLaengeP d) Finset.univ_nonempty
  exact ⟨σ, fun τ => hσ τ (Finset.mem_univ τ)⟩

/-- Brute Force prüft n! Reihenfolgen (mit festem Start (n−1)!, ungerichtet (n−1)!/2). -/
theorem anzahl_kandidaten (n : ℕ) : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-! ### Greedy ist nicht exakt: vier Städte auf einer Geraden

Positionen (um 2 verschoben, damit alles in ℕ liegt): Stadt 0 bei 2, Stadt 1 bei 3,
Stadt 2 bei 0, Stadt 3 bei 7. In einer Dimension ist der euklidische Abstand |a − b|. -/

/-- |a − b| für natürliche Zahlen. -/
def abstand (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- Positionen der vier Städte. -/
def positionen : List ℕ := [2, 3, 0, 7]

/-- Abstand der Städte i und j. -/
def dGerade (i j : ℕ) : ℕ := abstand (positionen.getD i 0) (positionen.getD j 0)

/-- Länge eines Weges (Liste von Städten). -/
def kettenlaenge : List ℕ → ℕ
  | a :: b :: rest => dGerade a b + kettenlaenge (b :: rest)
  | _ => 0

/-- Länge der geschlossenen Rundreise. -/
def rundreise (t : List ℕ) : ℕ := kettenlaenge (t ++ t.take 1)

/-- Nächster Nachbar von `aktuell` unter den offenen Städten (wie `min(..., key=...)`). -/
def naechster (aktuell : ℕ) : List ℕ → Option ℕ
  | [] => none
  | j :: rest =>
    some (rest.foldl
      (fun best x => if dGerade aktuell x < dGerade aktuell best then x else best) j)

/-- Greedy-Route ab `aktuell` (mit Schrittzähler `fuel` für die Terminierung). -/
def nnRoute : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, aktuell, offen =>
    match naechster aktuell offen with
    | none => []
    | some j => j :: nnRoute fuel j (offen.erase j)

/-- Die Greedy-Rundreise ab Stadt 0 (wie `02-greedy-tsp.py`). -/
def greedyTour : List ℕ := 0 :: nnRoute 3 0 [1, 2, 3]

/-- Alle sechs Rundreisen mit Start in Stadt 0. -/
def alleTouren : List (List ℕ) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1]]

theorem greedyTour_wert : greedyTour = [0, 1, 2, 3] := by decide

theorem greedy_laenge : rundreise greedyTour = 16 := by decide

theorem optimum_laenge : rundreise [0, 1, 3, 2] = 14 := by decide

/-- Die Liste enthält 3! = 6 verschiedene Rundreisen, jede beginnt bei Stadt 0 und besucht
    alle vier Städte genau einmal; das sind alle Rundreisen mit Start 0. -/
theorem alleTouren_vollstaendig :
    alleTouren.length = Nat.factorial 3 ∧ alleTouren.Nodup ∧
      ∀ t ∈ alleTouren, t.length = 4 ∧ t.head? = some 0 ∧ ∀ i ∈ [0, 1, 2, 3], i ∈ t := by
  decide

/-- 14 ist das Optimum: Keine Rundreise ist kürzer. -/
theorem optimum_ist_minimal : ∀ t ∈ alleTouren, 14 ≤ rundreise t := by decide

/-- **Greedy ist nicht exakt**: 16 > 14. -/
theorem greedy_nicht_optimal : rundreise [0, 1, 3, 2] < rundreise greedyTour := by decide

end Algorithmen

/-! ## Teil F – Informationsschranken und Optimalitätsregionen (aus dem ChatGPT-Verlauf, geprüft)

* Ein binärer Entscheidungsbaum der Tiefe T hat höchstens 2^T Blätter. Um (n−1)!/2
  mögliche optimale Touren zu unterscheiden, braucht man daher Tiefe ≥ log₂((n−1)!/2).
* Diese Schranke ist aber nur polynomiell: n! ≤ 2^(n·n). Die bloße Zahl der Touren kann
  also keine superpolynomielle Untergrenze liefern (ChatGPTs Selbstkorrektur, bestätigt).
* Jede Tour ist für eine passende Kostenfunktion eindeutig optimal (0 auf ihren Kanten,
  1 sonst): Alle (n−1)!/2 Optimalitätsregionen sind nichtleer.
-/

section Schranken

/-- Binärer Entscheidungsbaum mit Ausgaben vom Typ α an den Blättern. -/
inductive Entscheidungsbaum (α : Type) where
  /-- Blatt mit einer Ausgabe. -/
  | blatt : α → Entscheidungsbaum α
  /-- Vergleichsknoten mit zwei Teilbäumen. -/
  | knoten : Entscheidungsbaum α → Entscheidungsbaum α → Entscheidungsbaum α

namespace Entscheidungsbaum

variable {α : Type}

/-- Tiefe = Zahl der Vergleiche im längsten Pfad. -/
def tiefe : Entscheidungsbaum α → ℕ
  | blatt _ => 0
  | knoten l r => max l.tiefe r.tiefe + 1

/-- Liste der Blätter (Ausgaben). -/
def blaetter : Entscheidungsbaum α → List α
  | blatt a => [a]
  | knoten l r => l.blaetter ++ r.blaetter

/-- Höchstens 2^Tiefe Blätter. -/
theorem blaetter_le (t : Entscheidungsbaum α) : t.blaetter.length ≤ 2 ^ t.tiefe := by
  induction t with
  | blatt a => simp [blaetter, tiefe]
  | knoten l r ihl ihr =>
    simp only [blaetter, tiefe, List.length_append, pow_succ]
    have h1 : 2 ^ l.tiefe ≤ 2 ^ max l.tiefe r.tiefe :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ r.tiefe ≤ 2 ^ max l.tiefe r.tiefe :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega

/-- Informationsschranke: Muss der Baum jede Ausgabe aus S erreichen können, so ist
    |S| ≤ 2^Tiefe, also Tiefe ≥ log₂ |S|. -/
theorem tiefe_untere_schranke (t : Entscheidungsbaum α) (S : Finset α)
    (h : ∀ a ∈ S, a ∈ t.blaetter) : S.card ≤ 2 ^ t.tiefe := by
  classical
  have hsub : S ⊆ t.blaetter.toFinset := fun a ha => List.mem_toFinset.mpr (h a ha)
  calc S.card ≤ t.blaetter.toFinset.card := Finset.card_le_card hsub
    _ ≤ t.blaetter.length := List.toFinset_card_le _
    _ ≤ 2 ^ t.tiefe := blaetter_le t

end Entscheidungsbaum

/-- n ≤ 2^n. -/
theorem le_zwei_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h : 0 < 2 ^ m := Nat.two_pow_pos m
    rw [pow_succ]
    omega

/-- n! ≤ nⁿ. -/
theorem fakultaet_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (le_refl _) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m))

/-- **Die Informationsschranke ist polynomiell**: n! ≤ 2^(n·n). Ein Entscheidungsbaum
    der Tiefe n² hätte also genug Blätter für alle Touren – die Zahl der Touren allein
    erzwingt keine superpolynomielle Laufzeit. -/
theorem fakultaet_le_zwei_pow (n : ℕ) : n.factorial ≤ 2 ^ (n * n) :=
  calc n.factorial ≤ n ^ n := fakultaet_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (le_zwei_pow n) n
    _ = 2 ^ (n * n) := (pow_mul 2 n n).symm

/-- **Jede Tour ist für passende Kosten eindeutig optimal** (Optimalitätsregionen sind
    nichtleer). Touren werden als Kantenmengen gleicher Größe modelliert; die Kosten sind
    0 auf den Kanten von T und 1 sonst. -/
theorem tour_eindeutig_optimal {E : Type*} [DecidableEq E] (T T' : Finset E)
    (hcard : T'.card = T.card) (hne : T' ≠ T) :
    ∑ e ∈ T, (if e ∈ T then (0 : ℕ) else 1) <
      ∑ e ∈ T', (if e ∈ T then (0 : ℕ) else 1) := by
  have h0 : ∑ e ∈ T, (if e ∈ T then (0 : ℕ) else 1) = 0 :=
    Finset.sum_eq_zero (fun e he => by simp [he])
  rw [h0]
  have hnsub : ¬ T' ⊆ T := fun hsub => hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨e, he', heT⟩ := Finset.not_subset.mp hnsub
  have hle : (if e ∈ T then (0 : ℕ) else 1) ≤ ∑ x ∈ T', (if x ∈ T then (0 : ℕ) else 1) :=
    Finset.single_le_sum (f := fun x => if x ∈ T then (0 : ℕ) else 1)
      (fun _ _ => Nat.zero_le _) he'
  simp only [heT, ↓reduceIte] at hle
  omega

end Schranken

/-! ## Teil G – Frage 1: Wie klein kann |√a₁ + … + √aₙ − k| werden? (Claude, Münch)

Für die Zugehörigkeit des euklidischen TSP zu NP bräuchte man eine Lückenschranke, die
polynomiell viele Bits erlaubt (Teil D, `LueckenHypothese`). Für eine und zwei Wurzeln
ist das hier bewiesen, mit expliziten Konstanten. Für zwei Wurzeln ist das die Schranke
von Angluin und Eisenstat (≳ N^(-3/2) bei aᵢ ≤ N). Ab drei Wurzeln ist die richtige
Größenordnung offen; der Quadriertrick wächst dann auf 2ⁿ Terme. -/

section Luecken

/-- Eine Wurzel: Ist a keine Quadratzahl k², so gilt |√a − k| · (√a + k) ≥ 1,
    also |√a − k| ≥ 1/(√a + k). -/
theorem eine_wurzel_luecke (a k : ℕ) (hne : a ≠ k ^ 2) :
    1 ≤ |Real.sqrt a - k| * (Real.sqrt a + k) := by
  have hx : Real.sqrt (a : ℝ) ^ 2 = a := Real.sq_sqrt (Nat.cast_nonneg a)
  have hpos : 0 ≤ Real.sqrt (a : ℝ) + k := add_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg k)
  have hz : ((a : ℤ) - (k : ℤ) ^ 2) ≠ 0 := by
    intro h
    apply hne
    have h' : (a : ℤ) = (k : ℤ) ^ 2 := sub_eq_zero.mp h
    exact_mod_cast h'
  have h1 : (1 : ℝ) ≤ |(((a : ℤ) - (k : ℤ) ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz
  calc (1 : ℝ) ≤ |(((a : ℤ) - (k : ℤ) ^ 2 : ℤ) : ℝ)| := h1
    _ = |Real.sqrt a - k| * (Real.sqrt a + k) := by
      rw [← abs_of_nonneg hpos, ← abs_mul]
      congr 1
      push_cast
      linear_combination -hx

/-- Reeller Kern der Zwei-Wurzel-Schranke: Ist (x+y−k)(x+y+k) = t + u mit u ≥ 0, und ist
    entweder |u² − t²| ≥ 1 oder u² = t² mit t ≤ 0 oder t ≥ 1, dann gilt
    |x + y − k| · (x + y + k) · (u + |t|) ≥ 1. -/
theorem luecke_kern (x y k t u : ℝ) (hk0 : 0 ≤ k) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hu0 : 0 ≤ u) (hkey : (x + y - k) * (x + y + k) = t + u) (hne : x + y ≠ k)
    (hint : 1 ≤ |u ^ 2 - t ^ 2| ∨ (u ^ 2 = t ^ 2 ∧ (t ≤ 0 ∨ 1 ≤ t))) :
    1 ≤ |x + y - k| * (x + y + k) * (u + |t|) := by
  have hS : |x + y - k| * (x + y + k) = |t + u| := by
    rw [← hkey, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x + y + k)]
  rw [hS]
  rcases hint with h1 | ⟨hsq, ht⟩
  · have h2 : |u - t| ≤ u + |t| := by
      rw [abs_le]
      constructor
      · linarith [le_abs_self t, neg_abs_le t]
      · linarith [le_abs_self t, neg_abs_le t]
    have h3 : |u ^ 2 - t ^ 2| = |t + u| * |u - t| := by
      rw [← abs_mul]
      congr 1
      ring
    calc (1 : ℝ) ≤ |u ^ 2 - t ^ 2| := h1
      _ = |t + u| * |u - t| := h3
      _ ≤ |t + u| * (u + |t|) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  · have hu : u = |t| := by
      have h := (sq_eq_sq_iff_abs_eq_abs u t).mp hsq
      rwa [abs_of_nonneg hu0] at h
    rcases ht with ht | ht
    · exfalso
      have h0 : (x + y - k) * (x + y + k) = 0 := by
        rw [hkey, hu, abs_of_nonpos ht]
        ring
      rcases mul_eq_zero.mp h0 with h | h
      · exact hne (by linarith)
      · exact hne (by linarith)
    · have htpos : 0 < t := by linarith
      rw [hu, abs_of_pos htpos, abs_of_pos (by linarith : (0 : ℝ) < t + t)]
      nlinarith

/-- **Zwei Wurzeln (explizite Form der Schranke von Angluin und Eisenstat).**
    Ist √a + √b ≠ k, so gilt
    |√a + √b − k| · (√a + √b + k) · (2√a√b + |a + b − k²|) ≥ 1.
    Für a, b ≤ N und das nächstgelegene k ist die rechte Klammer O(N), die mittlere
    O(√N): Der Abstand ist mindestens von der Größenordnung N^(-3/2). -/
theorem zwei_wurzeln_luecke (a b k : ℕ) (hne : Real.sqrt a + Real.sqrt b ≠ k) :
    1 ≤ |Real.sqrt a + Real.sqrt b - k| * (Real.sqrt a + Real.sqrt b + k) *
      (2 * Real.sqrt a * Real.sqrt b + |(a : ℝ) + b - (k : ℝ) ^ 2|) := by
  have hx : Real.sqrt (a : ℝ) ^ 2 = a := Real.sq_sqrt (Nat.cast_nonneg a)
  have hy : Real.sqrt (b : ℝ) ^ 2 = b := Real.sq_sqrt (Nat.cast_nonneg b)
  have hx0 := Real.sqrt_nonneg (a : ℝ)
  have hy0 := Real.sqrt_nonneg (b : ℝ)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hut : (2 * Real.sqrt a * Real.sqrt b) ^ 2 - ((a : ℝ) + b - (k : ℝ) ^ 2) ^ 2 =
      ((4 * (a : ℤ) * b - ((a : ℤ) + b - (k : ℤ) ^ 2) ^ 2 : ℤ) : ℝ) := by
    push_cast
    linear_combination (4 * Real.sqrt (b : ℝ) ^ 2) * hx + (4 * (a : ℝ)) * hy
  apply luecke_kern _ _ _ _ _ hk0 hx0 hy0 (by positivity)
  · linear_combination hx + hy
  · exact hne
  · by_cases hz : 4 * (a : ℤ) * b - ((a : ℤ) + b - (k : ℤ) ^ 2) ^ 2 = 0
    · right
      have hz' : ((4 * (a : ℤ) * b - ((a : ℤ) + b - (k : ℤ) ^ 2) ^ 2 : ℤ) : ℝ) = 0 := by
        exact_mod_cast hz
      refine ⟨by linarith [hut, hz'], ?_⟩
      by_cases h : (a : ℤ) + b - (k : ℤ) ^ 2 ≤ 0
      · left
        exact_mod_cast h
      · right
        have h1 : (1 : ℤ) ≤ (a : ℤ) + b - (k : ℤ) ^ 2 := by linarith [not_le.mp h]
        exact_mod_cast h1
    · left
      rw [hut]
      exact_mod_cast Int.one_le_abs hz

end Luecken

/-! ## Teil H – Frage 2: Jedes kreuzungsfreie Randmatching ist eindeutig optimal (Claude)

Konstruktion: k Randpunkte (2i, 0) auf der Trennlinie y = 0. Jeder Bogen (a, b) des
oberen Matchings M wird als Kette von Gitterpunkten im Abstand 1 gezeichnet (hoch, quer,
runter), verschachtelte Bögen mit 2 Einheiten Abstand. Unten ergänzt ein kreuzungsfreies
Matching M' die Bögen zu einem einzigen Kreis (Mäander). Dann bilden alle Punkte genau
einen Kreis aus Einheitskanten, und jede andere Rundreise ist länger (Sätze unten): Die
eindeutige optimale Tour induziert oberhalb der Linie genau M. Für k = 4 und k = 6 sind
alle 2 + 5 Instanzen hier durch Rechnung im Kern geprüft (`decide +kernel`); für k ≤ 14
(625 Matchings) zusätzlich mit `tsp-forschungsfragen.py`. Das Prinzip „Gitter-TSP hat
Länge n genau dann, wenn der Gittergraph hamiltonsch ist“ stammt aus den
NP-Schwere-Beweisen für Gittergraphen (Itai, Papadimitriou, Szwarcfiter 1982). -/

section Gitter

/-- Euklidischer Abstand zweier Gitterpunkte (wie in Teil C/D). -/
noncomputable def gAbstand (p q : ℤ × ℤ) : ℝ := eukl (alsReell p) (alsReell q)

/-- Verschiedene Gitterpunkte haben quadrierten Abstand mindestens 1. -/
theorem quadAbstand_ge_eins {p q : ℤ × ℤ} (h : p ≠ q) : 1 ≤ quadAbstand p q := by
  unfold quadAbstand
  by_contra hc
  have h0 : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 0 := by linarith [not_le.mp hc]
  have h1 : (p.1 - q.1) ^ 2 = 0 := by
    linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have h2 : (p.2 - q.2) ^ 2 = 0 := by
    linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  apply h
  exact Prod.ext (sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1))
    (sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2))

/-- Verschiedene Gitterpunkte haben euklidischen Abstand mindestens 1. -/
theorem eins_le_gAbstand {p q : ℤ × ℤ} (h : p ≠ q) : 1 ≤ gAbstand p q := by
  unfold gAbstand
  rw [eukl_ganzzahlig]
  have h1 : (1 : ℝ) ≤ ((quadAbstand p q : ℤ) : ℝ) := by exact_mod_cast quadAbstand_ge_eins h
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_one] at h2

/-- Ist der Abstand nicht genau 1, so ist er mindestens √2. -/
theorem wurzel_zwei_le_gAbstand {p q : ℤ × ℤ} (h : p ≠ q) (h1 : quadAbstand p q ≠ 1) :
    Real.sqrt 2 ≤ gAbstand p q := by
  unfold gAbstand
  rw [eukl_ganzzahlig]
  have h0 := quadAbstand_ge_eins h
  have h2 : (2 : ℝ) ≤ ((quadAbstand p q : ℤ) : ℝ) := by
    have : (2 : ℤ) ≤ quadAbstand p q := by omega
    exact_mod_cast this
  exact Real.sqrt_le_sqrt h2

/-- √2 > 1. -/
theorem eins_lt_wurzel_zwei : (1 : ℝ) < Real.sqrt 2 := by
  have h := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)
  rwa [Real.sqrt_one] at h

/-- **Untere Schranke für Gitter-Rundreisen.** Besucht eine Rundreise n Gitterpunkte und
    sind aufeinanderfolgende Punkte stets verschieden, so ist sie mindestens n lang. -/
theorem gitter_tour_untere_schranke {n : ℕ} (pts : Fin n → ℤ × ℤ) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, pts (σ i) ≠ pts (σ (finRotate n i))) :
    (n : ℝ) ≤ ∑ i, gAbstand (pts (σ i)) (pts (σ (finRotate n i))) := by
  calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => eins_le_gAbstand (h i))

/-- **Eindeutigkeit.** Benutzt die Rundreise auch nur eine Kante, die keine Einheitskante
    ist, so ist sie echt länger als n (sogar um mindestens √2 − 1). Eine Rundreise der
    Länge n besteht also nur aus Einheitskanten. -/
theorem gitter_tour_echt_laenger {n : ℕ} (pts : Fin n → ℤ × ℤ) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, pts (σ i) ≠ pts (σ (finRotate n i)))
    (hlang : ∃ j, quadAbstand (pts (σ j)) (pts (σ (finRotate n j))) ≠ 1) :
    (n : ℝ) < ∑ i, gAbstand (pts (σ i)) (pts (σ (finRotate n i))) := by
  obtain ⟨j, hj⟩ := hlang
  have hj' : (1 : ℝ) < gAbstand (pts (σ j)) (pts (σ (finRotate n j))) :=
    lt_of_lt_of_le eins_lt_wurzel_zwei (wurzel_zwei_le_gAbstand (h j) hj)
  calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
    _ < _ := Finset.sum_lt_sum (fun i _ => eins_le_gAbstand (h i)) ⟨j, Finset.mem_univ _, hj'⟩

/-- Kanten des geschlossenen Kreises einer Punktliste. -/
def kreisKanten (c : List (ℤ × ℤ)) : List ((ℤ × ℤ) × (ℤ × ℤ)) := c.zip (c.tail ++ c.take 1)

/-- Anzahl der Punkte der Liste im Abstand genau 1 von p. -/
def einheitsGrad (c : List (ℤ × ℤ)) (p : ℤ × ℤ) : ℕ :=
  (c.filter (fun q => quadAbstand p q == 1)).length

/-- Prüfung: Punkte verschieden, alle Kreiskanten haben Länge 1, und jeder Punkt hat genau
    zwei Nachbarn im Abstand 1. Dann ist der Einheitsabstandsgraph genau dieser eine Kreis;
    nach `gitter_tour_untere_schranke` und `gitter_tour_echt_laenger` ist er die eindeutige
    optimale Rundreise. -/
abbrev einheitsKreis (c : List (ℤ × ℤ)) : Prop :=
  c.Nodup ∧ (kreisKanten c).all (fun e => quadAbstand e.1 e.2 == 1) = true ∧
    c.all (fun p => einheitsGrad c p == 2) = true

/-- k = 4, oberes Matching (0,1), (2,3); Ergänzung unten (0,3), (1,2); 32 Punkte. -/
def rand4_1 : List (ℤ × ℤ) :=
  [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (2, -1),
    (2, -2), (3, -2), (4, -2), (4, -1), (4, 0), (4, 1), (4, 2), (5, 2),
    (6, 2), (6, 1), (6, 0), (6, -1), (6, -2), (6, -3), (6, -4), (5, -4),
    (4, -4), (3, -4), (2, -4), (1, -4), (0, -4), (0, -3), (0, -2), (0, -1)]

/-- k = 4, oberes Matching (0,3), (1,2); Ergänzung unten (0,1), (2,3); 32 Punkte. -/
def rand4_2 : List (ℤ × ℤ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 4), (2, 4), (3, 4),
    (4, 4), (5, 4), (6, 4), (6, 3), (6, 2), (6, 1), (6, 0), (6, -1),
    (6, -2), (5, -2), (4, -2), (4, -1), (4, 0), (4, 1), (4, 2), (3, 2),
    (2, 2), (2, 1), (2, 0), (2, -1), (2, -2), (1, -2), (0, -2), (0, -1)]

/-- k = 6, oberes Matching (0,1), (2,3), (4,5); Ergänzung unten (0,5), (1,2), (3,4); 48 Punkte. -/
def rand6_1 : List (ℤ × ℤ) :=
  [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (2, -1),
    (2, -2), (3, -2), (4, -2), (4, -1), (4, 0), (4, 1), (4, 2), (5, 2),
    (6, 2), (6, 1), (6, 0), (6, -1), (6, -2), (7, -2), (8, -2), (8, -1),
    (8, 0), (8, 1), (8, 2), (9, 2), (10, 2), (10, 1), (10, 0), (10, -1),
    (10, -2), (10, -3), (10, -4), (9, -4), (8, -4), (7, -4), (6, -4), (5, -4),
    (4, -4), (3, -4), (2, -4), (1, -4), (0, -4), (0, -3), (0, -2), (0, -1)]

/-- k = 6, oberes Matching (0,1), (2,5), (3,4); Ergänzung unten (0,3), (1,2), (4,5); 52 Punkte. -/
def rand6_2 : List (ℤ × ℤ) :=
  [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (2, -1),
    (2, -2), (3, -2), (4, -2), (4, -1), (4, 0), (4, 1), (4, 2), (4, 3),
    (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (10, 3),
    (10, 2), (10, 1), (10, 0), (10, -1), (10, -2), (9, -2), (8, -2), (8, -1),
    (8, 0), (8, 1), (8, 2), (7, 2), (6, 2), (6, 1), (6, 0), (6, -1),
    (6, -2), (6, -3), (6, -4), (5, -4), (4, -4), (3, -4), (2, -4), (1, -4),
    (0, -4), (0, -3), (0, -2), (0, -1)]

/-- k = 6, oberes Matching (0,3), (1,2), (4,5); Ergänzung unten (0,1), (2,5), (3,4); 52 Punkte. -/
def rand6_3 : List (ℤ × ℤ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 4), (2, 4), (3, 4),
    (4, 4), (5, 4), (6, 4), (6, 3), (6, 2), (6, 1), (6, 0), (6, -1),
    (6, -2), (7, -2), (8, -2), (8, -1), (8, 0), (8, 1), (8, 2), (9, 2),
    (10, 2), (10, 1), (10, 0), (10, -1), (10, -2), (10, -3), (10, -4), (9, -4),
    (8, -4), (7, -4), (6, -4), (5, -4), (4, -4), (4, -3), (4, -2), (4, -1),
    (4, 0), (4, 1), (4, 2), (3, 2), (2, 2), (2, 1), (2, 0), (2, -1),
    (2, -2), (1, -2), (0, -2), (0, -1)]

/-- k = 6, oberes Matching (0,5), (1,2), (3,4); Ergänzung unten (0,1), (2,3), (4,5); 48 Punkte. -/
def rand6_4 : List (ℤ × ℤ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 4), (2, 4), (3, 4),
    (4, 4), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4), (10, 3),
    (10, 2), (10, 1), (10, 0), (10, -1), (10, -2), (9, -2), (8, -2), (8, -1),
    (8, 0), (8, 1), (8, 2), (7, 2), (6, 2), (6, 1), (6, 0), (6, -1),
    (6, -2), (5, -2), (4, -2), (4, -1), (4, 0), (4, 1), (4, 2), (3, 2),
    (2, 2), (2, 1), (2, 0), (2, -1), (2, -2), (1, -2), (0, -2), (0, -1)]

/-- k = 6, oberes Matching (0,5), (1,4), (2,3); Ergänzung unten (0,3), (1,2), (4,5); 68 Punkte. -/
def rand6_5 : List (ℤ × ℤ) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 6),
    (2, 6), (3, 6), (4, 6), (5, 6), (6, 6), (7, 6), (8, 6), (9, 6),
    (10, 6), (10, 5), (10, 4), (10, 3), (10, 2), (10, 1), (10, 0), (10, -1),
    (10, -2), (9, -2), (8, -2), (8, -1), (8, 0), (8, 1), (8, 2), (8, 3),
    (8, 4), (7, 4), (6, 4), (5, 4), (4, 4), (3, 4), (2, 4), (2, 3),
    (2, 2), (2, 1), (2, 0), (2, -1), (2, -2), (3, -2), (4, -2), (4, -1),
    (4, 0), (4, 1), (4, 2), (5, 2), (6, 2), (6, 1), (6, 0), (6, -1),
    (6, -2), (6, -3), (6, -4), (5, -4), (4, -4), (3, -4), (2, -4), (1, -4),
    (0, -4), (0, -3), (0, -2), (0, -1)]

/-! Alle sieben Instanzen bilden genau einen Kreis aus Einheitskanten: Ihre eindeutige
optimale Rundreise induziert oberhalb von y = 0 das jeweilige Matching. -/

theorem rand4_1_ok : einheitsKreis rand4_1 := by decide +kernel

theorem rand4_2_ok : einheitsKreis rand4_2 := by decide +kernel

theorem rand6_1_ok : einheitsKreis rand6_1 := by decide +kernel

theorem rand6_2_ok : einheitsKreis rand6_2 := by decide +kernel

theorem rand6_3_ok : einheitsKreis rand6_3 := by decide +kernel

theorem rand6_4_ok : einheitsKreis rand6_4 := by decide +kernel

theorem rand6_5_ok : einheitsKreis rand6_5 := by decide +kernel

end Gitter

/-! ## Teil I – Frage 3: Münchs Vakuumierungsalgorithmus (Münch; formalisiert mit Claude)

Münchs Vakuumierungsalgorithmus (13.12.2025) legt einen elastischen Kreis um alle Punkte
und saugt ihn zu einem Sogpunkt s hin zusammen. Als Rundreise ergibt sich die Reihenfolge
der Punkte nach ihrem Winkel um s (so auch der letzte Schritt `stretch_to_points` in
Münchs Simulation `04-simulation-tsp.py`). Im Bericht bewiesen: Liegt s im Inneren der
konvexen Hülle, ist die Vakuum-Tour genau dann optimal, wenn die optimale Tour ein bezüglich
s sternförmiges Polygon ist. Hier formal: ein Gitter-Gegenbeispiel nach dem Vorbild von
Münchs eigener Falsifikation „Christmas ain't Halloween“ (14.12.2025). Acht Punkte auf
dem Rand des Quadrats [−10, 10]², acht innere Punkte nahe der Mitte, Sogpunkt (0, 0).
Die Winkelreihenfolge wechselt zwischen außen und innen; das ist nachweislich länger als
eine Rundreise, die erst das Quadrat abfährt und die inneren Punkte als Abstecher
mitnimmt. Die Abschätzung nutzt nur √(dx² + dy²) ≥ max(|dx|, |dy|) und
√(dx² + dy²) ≤ |dx| + |dy|; die exakten Längen (160,83 gegen 101,76) stehen im Bericht. -/

section Vakuum

/-- |z| für ganze Zahlen, als Fallunterscheidung (auswertbar mit `decide`). -/
def betrag (z : ℤ) : ℤ := if z < 0 then -z else z

/-- Maximum zweier ganzer Zahlen, als Fallunterscheidung. -/
def maxZ (a b : ℤ) : ℤ := if a ≤ b then b else a

theorem betrag_cast (z : ℤ) : ((betrag z : ℤ) : ℝ) = |(z : ℝ)| := by
  unfold betrag
  split_ifs with h
  · push_cast
    rw [abs_of_neg (show (z : ℝ) < 0 by exact_mod_cast h)]
  · rw [abs_of_nonneg (show (0 : ℝ) ≤ z by exact_mod_cast (not_lt.mp h))]

theorem maxZ_cast (a b : ℤ) : ((maxZ a b : ℤ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  unfold maxZ
  split_ifs with h
  · rw [max_eq_right (show (a : ℝ) ≤ b by exact_mod_cast h)]
  · rw [max_eq_left (show (b : ℝ) ≤ a by exact_mod_cast (le_of_lt (not_le.mp h)))]

/-- √(a² + b²) ≥ max(|a|, |b|). -/
theorem max_abs_le_sqrt (a b : ℝ) : max |a| |b| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  apply max_le
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg a))

/-- √(a² + b²) ≤ |a| + |b|. -/
theorem sqrt_le_abs_add_abs (a b : ℝ) : Real.sqrt (a ^ 2 + b ^ 2) ≤ |a| + |b| := by
  have hnn : 0 ≤ |a| + |b| := by positivity
  calc Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt ((|a| + |b|) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]
    _ = |a| + |b| := Real.sqrt_sq hnn

/-- Tschebyschow-Schritt: max(|dx|, |dy|) als ganze Zahl. -/
def chebSchritt (p q : ℤ × ℤ) : ℤ := maxZ (betrag (p.1 - q.1)) (betrag (p.2 - q.2))

/-- Manhattan-Schritt: |dx| + |dy| als ganze Zahl. -/
def l1Schritt (p q : ℤ × ℤ) : ℤ := betrag (p.1 - q.1) + betrag (p.2 - q.2)

theorem cheb_le_gAbstand (p q : ℤ × ℤ) : ((chebSchritt p q : ℤ) : ℝ) ≤ gAbstand p q := by
  unfold chebSchritt gAbstand
  rw [eukl_ganzzahlig, maxZ_cast, betrag_cast, betrag_cast]
  unfold quadAbstand
  push_cast
  exact max_abs_le_sqrt _ _

theorem gAbstand_le_l1 (p q : ℤ × ℤ) : gAbstand p q ≤ ((l1Schritt p q : ℤ) : ℝ) := by
  unfold l1Schritt gAbstand
  rw [eukl_ganzzahlig]
  push_cast
  rw [betrag_cast, betrag_cast]
  unfold quadAbstand
  push_cast
  exact sqrt_le_abs_add_abs _ _

/-- Länge eines Weges durch Gitterpunkte (euklidisch). -/
noncomputable def wegLaenge : List (ℤ × ℤ) → ℝ
  | p :: q :: rest => gAbstand p q + wegLaenge (q :: rest)
  | _ => 0

/-- Untere Schranke eines Weges: Summe der Tschebyschow-Schritte. -/
def chebWeg : List (ℤ × ℤ) → ℤ
  | p :: q :: rest => chebSchritt p q + chebWeg (q :: rest)
  | _ => 0

/-- Obere Schranke eines Weges: Summe der Manhattan-Schritte. -/
def l1Weg : List (ℤ × ℤ) → ℤ
  | p :: q :: rest => l1Schritt p q + l1Weg (q :: rest)
  | _ => 0

theorem chebWeg_le : ∀ l : List (ℤ × ℤ), ((chebWeg l : ℤ) : ℝ) ≤ wegLaenge l
  | [] => by simp [chebWeg, wegLaenge]
  | [_] => by simp [chebWeg, wegLaenge]
  | p :: q :: rest => by
    have ih := chebWeg_le (q :: rest)
    have h := cheb_le_gAbstand p q
    simp only [chebWeg, wegLaenge]
    push_cast
    linarith

theorem le_l1Weg : ∀ l : List (ℤ × ℤ), wegLaenge l ≤ ((l1Weg l : ℤ) : ℝ)
  | [] => by simp [l1Weg, wegLaenge]
  | [_] => by simp [l1Weg, wegLaenge]
  | p :: q :: rest => by
    have ih := le_l1Weg (q :: rest)
    have h := gAbstand_le_l1 p q
    simp only [l1Weg, wegLaenge]
    push_cast
    linarith

/-- Länge der geschlossenen Rundreise durch die Liste. -/
noncomputable def rundLaenge (c : List (ℤ × ℤ)) : ℝ := wegLaenge (c ++ c.take 1)

/-- Münchs Vakuum-Tour im Gitterstern: Winkelreihenfolge um den Sogpunkt (0, 0)
    (berechnet mit `tsp-forschungsfragen.py`, Abschnitt 5). -/
def vakuumStern : List (ℤ × ℤ) :=
  [(-2, -1), (-10, -10), (-1, -2), (0, -10), (1, -2), (10, -10), (2, -1), (10, 0),
    (2, 1), (10, 10), (1, 2), (0, 10), (-1, 2), (-10, 10), (-2, 1), (-10, 0)]

/-- Eine kürzere Rundreise durch dieselben 16 Punkte (die optimale nach Held-Karp). -/
def abstecherTour : List (ℤ × ℤ) :=
  [(10, 0), (10, -10), (0, -10), (1, -2), (2, -1), (2, 1), (1, 2), (-1, 2),
    (-2, 1), (-2, -1), (-1, -2), (-10, -10), (-10, 0), (-10, 10), (0, 10), (10, 10)]

/-- Beide Rundreisen besuchen dieselben Punkte. -/
theorem gleiche_punkte : vakuumStern.Perm abstecherTour := by decide +kernel

theorem vakuumStern_cheb : chebWeg (vakuumStern ++ vakuumStern.take 1) = 136 := by
  decide +kernel

theorem abstecherTour_l1 : l1Weg (abstecherTour ++ abstecherTour.take 1) = 110 := by
  decide +kernel

/-- **Münchs Vakuum-Tour ist hier nicht optimal:** Sie ist mindestens 136 lang, die
    Abstecher-Tour höchstens 110. Das Verhältnis ist also mindestens 136/110 > 1,23. -/
theorem vakuum_nicht_optimal : rundLaenge abstecherTour < rundLaenge vakuumStern := by
  have h1 := chebWeg_le (vakuumStern ++ vakuumStern.take 1)
  have h2 := le_l1Weg (abstecherTour ++ abstecherTour.take 1)
  rw [vakuumStern_cheb] at h1
  rw [abstecherTour_l1] at h2
  unfold rundLaenge
  push_cast at h1 h2
  linarith

end Vakuum

end TSPcollaboration
