/-
Copyright (c) 2026 Marc-Michel Münch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marc-Michel Münch, Claude (Anthropic)
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# K-Means, Mittelpunktsbegriffe und das P-NP-Problem

Eine Lean-4-Formalisierung und kritische Analyse eines Beweisansatzes, in einer einzigen Datei.

**Autor:** Marc-Michel Münch, Student im 3. Semester des Bachelorstudiengangs Informatik (B.Sc.),
Hochschule für Wirtschaft und Recht Berlin. Zudem Selbststudium nach den Curricula der
Open Source Society University (OSSU) für Informatik und Mathematik: frei zugängliche
Lehrpläne aus Onlinekursen, die sich an Inhalt und Umfang eines Bachelorstudiums orientieren
und ohne formalen Abschluss absolviert werden. Eigene Forks (GitHub-Benutzername `Cranjah`):
* <https://github.com/Cranjah/Curriculum-Computer-Science-OSSU>
* <https://github.com/Cranjah/Curriculum-Mathematics-OSSU>

**Wissenschaftliche Mitarbeit (federführend):** Claude (Anthropic): Formalisierung und Beweise
in Lean 4, Analyse, Experimente und Ausarbeitung des Forschungsberichts.

**Wichtig:** Das P-NP-Problem wird hier *nicht* gelöst. Teil 6 zeigt formal, warum ein
Argument über verschiedene Mittelpunktsbegriffe P vs. NP nicht entscheiden kann.

## Aufbau

* Teil 1: Der Schwerpunkt als optimaler Mittelpunkt (Steiner/König–Huygens)
* Teil 2: Clusterungen, Lloyd-Algorithmus, Reduktionssatz, Voronoi-Eigenschaft
* Teil 3: Geometrie optimaler Clusterungen (Hyperebenen, 1D-Schwellen)
* Teil 4: Andere Mittelpunktsbegriffe (Median, Spannweitenmitte, Rechteck-Methode)
* Teil 5: Beispiel `0, 1, 4, 5, 6, 11` mit drei verschiedenen Optima
* Teil 6: Axiomatisches Komplexitätsmodell und Unabhängigkeitssatz
* Teil 7: Axiom-Prüfung aller Hauptsätze (eine einzige Meldung)
-/

/-! ================================================================ -/

/-!
## Teil 1: Der Schwerpunkt als optimaler Mittelpunkt

Wir arbeiten in einem beliebigen reellen Innenproduktraum `E`
(z. B. `EuclideanSpace ℝ (Fin d)`, also dem üblichen `ℝ^d`).

Hauptergebnis: der **Satz von Steiner / König–Huygens**

  `∑ ‖xᵢ - c‖² = ∑ ‖xᵢ - μ‖² + n · ‖μ - c‖²`,

wobei `μ` der Schwerpunkt ist. Daraus folgt: Für eine *feste* Punktmenge ist der
Schwerpunkt der eindeutige Minimierer der Summe der quadrierten Abstände.
Das „Mittelpunktsproblem“ von K-Means ist damit in geschlossener Form gelöst.
-/

open Finset
open scoped InnerProductSpace

namespace KMeans

section Mean

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ι : Type*}

/-- Der Schwerpunkt (das arithmetische Mittel) der Punkte `x i` mit `i ∈ s`.
Für `s = ∅` liefert die Definition per Konvention `0`. -/
noncomputable def mean (s : Finset ι) (x : ι → V) : V :=
  ((s.card : ℝ)⁻¹) • ∑ i ∈ s, x i

lemma card_smul_mean (s : Finset ι) (x : ι → V) (hs : s.Nonempty) :
    (s.card : ℝ) • mean s x = ∑ i ∈ s, x i := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [mean, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- Die Abweichungen vom Schwerpunkt summieren sich zu Null. -/
lemma sum_sub_mean (s : Finset ι) (x : ι → V) (hs : s.Nonempty) :
    ∑ i ∈ s, (x i - mean s x) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    card_smul_mean s x hs, sub_self]

/-- **Äquivarianz unter linearen Abbildungen.** Der Schwerpunkt der Bilder ist das Bild
des Schwerpunkts. Insbesondere hängt der Schwerpunkt nicht von der Wahl des
Koordinatensystems ab (Drehungen, Spiegelungen, Skalierungen). -/
theorem mean_map {W : Type*} [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W)
    (s : Finset ι) (x : ι → V) :
    mean s (fun i => f (x i)) = f (mean s x) := by
  simp only [mean, map_smul, map_sum]

/-- **Äquivarianz unter Verschiebungen.** -/
theorem mean_add_const (s : Finset ι) (x : ι → V) (v : V) (hs : s.Nonempty) :
    mean s (fun i => x i + v) = mean s x + v := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp only [mean, Finset.sum_add_distrib, Finset.sum_const, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ h, one_smul]

end Mean

section SteinerKoenig

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

/-- Summe der quadrierten Abstände der Punkte `x i` (`i ∈ s`) zu einem Zentrum `c`. -/
def sqDist (s : Finset ι) (x : ι → E) (c : E) : ℝ :=
  ∑ i ∈ s, ‖x i - c‖ ^ 2

omit [InnerProductSpace ℝ E] in
lemma sqDist_nonneg (s : Finset ι) (x : ι → E) (c : E) : 0 ≤ sqDist s x c :=
  Finset.sum_nonneg (fun _ _ => by positivity)

/-- **Satz von Steiner / König–Huygens (Verschiebungssatz).**
Für jede endliche Punktmenge und jedes Zentrum `c` gilt
`∑ ‖xᵢ - c‖² = ∑ ‖xᵢ - μ‖² + |s| · ‖μ - c‖²`. -/
theorem sqDist_eq (s : Finset ι) (x : ι → E) (c : E) :
    sqDist s x c = sqDist s x (mean s x) + s.card * ‖mean s x - c‖ ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [sqDist]
  have key : ∀ i ∈ s, ‖x i - c‖ ^ 2 =
      ‖x i - mean s x‖ ^ 2 + 2 * ⟪x i - mean s x, mean s x - c⟫_ℝ
        + ‖mean s x - c‖ ^ 2 := by
    intro i _
    rw [← sub_add_sub_cancel (x i) (mean s x) c, norm_add_sq_real]
  unfold sqDist
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← sum_inner, sum_sub_mean s x hs, inner_zero_left, mul_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul]

/-- **Der Schwerpunkt ist optimal.** Unter allen möglichen Zentren minimiert der
Schwerpunkt die Summe der quadrierten Abstände. (Gilt auch für `s = ∅`.) -/
theorem sqDist_mean_le (s : Finset ι) (x : ι → E) (c : E) :
    sqDist s x (mean s x) ≤ sqDist s x c := by
  rw [sqDist_eq s x c]
  have : (0 : ℝ) ≤ s.card * ‖mean s x - c‖ ^ 2 := by positivity
  linarith

/-- **Eindeutigkeit.** Für nichtleeres `s` ist der Schwerpunkt der *einzige* Minimierer. -/
theorem sqDist_eq_min_iff (s : Finset ι) (x : ι → E) (hs : s.Nonempty) (c : E) :
    sqDist s x c = sqDist s x (mean s x) ↔ c = mean s x := by
  constructor
  · intro h
    rw [sqDist_eq s x c] at h
    have hc : (s.card : ℝ) * ‖mean s x - c‖ ^ 2 = 0 := by linarith
    have hpos : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    have h2 : ‖mean s x - c‖ ^ 2 = 0 := (mul_eq_zero.mp hc).resolve_left hpos
    have h3 : mean s x - c = 0 := by
      rwa [sq_eq_zero_iff, norm_eq_zero] at h2
    exact (sub_eq_zero.mp h3).symm
  · rintro rfl
    rfl

end SteinerKoenig

end KMeans

/-! ================================================================ -/

/-!
## Teil 2: Clusterungen, Lloyd-Algorithmus, Optimalität

* Eine Clusterung von `n` Punkten in `k` Cluster ist eine Zuordnung `a : ι → Fin k`.
* `cost x a c` = Summe der quadrierten Abstände jedes Punktes zum Zentrum seines Clusters.
* `J x a` = Kosten von `a`, wenn jedes Cluster seinen Schwerpunkt als Zentrum benutzt.

Hauptergebnisse:
1. `J_le_cost` (Update-Schritt): Für feste Zuordnung sind die Schwerpunkte optimal.
2. `exists_optimal` (Reduktionssatz): Das K-Means-Problem — eine Optimierung über
   kontinuierliche Zentren *und* diskrete Zuordnungen — reduziert sich exakt auf die
   Minimierung von `J` über die endlich vielen (`k^n`) Zuordnungen.
3. `J_lloyd_le`, `lloyd_terminates`: Lloyds Algorithmus senkt die Kosten monoton und
   wird nach endlich vielen Schritten stationär.
4. `optimal_voronoi`: In jeder optimalen Clusterung liegt jeder Punkt mindestens so nah an
   seinem eigenen Schwerpunkt wie an jedem anderen (Voronoi-Eigenschaft).
5. `variance_decomposition`: Gesamtstreuung = Innerhalb-Streuung + Zwischen-Streuung.
-/

open Finset
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace KMeans

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {k : ℕ}
variable (x : ι → E)

/-- Das `j`-te Cluster der Zuordnung `a`. -/
def cluster (a : ι → Fin k) (j : Fin k) : Finset ι :=
  univ.filter (fun i => a i = j)

/-- Kosten einer Zuordnung `a` bei gegebenen Zentren `c`. -/
def cost (a : ι → Fin k) (c : Fin k → E) : ℝ :=
  ∑ i, ‖x i - c (a i)‖ ^ 2

/-- Die Schwerpunkte der Cluster einer Zuordnung. -/
noncomputable def centroids (a : ι → Fin k) : Fin k → E :=
  fun j => mean (cluster a j) x

/-- Die K-Means-Zielfunktion als Funktion der Zuordnung allein. -/
noncomputable def J (a : ι → Fin k) : ℝ :=
  cost x a (centroids x a)

/-- Kosten zerfallen in eine Summe über die Cluster. -/
theorem cost_eq_sum_sqDist (a : ι → Fin k) (c : Fin k → E) :
    cost x a c = ∑ j, sqDist (cluster a j) x (c j) := by
  unfold cost sqDist cluster
  rw [← Finset.sum_fiberwise Finset.univ a (fun i => ‖x i - c (a i)‖ ^ 2)]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i hi => ?_))
  rw [(Finset.mem_filter.mp hi).2]

/-- **Update-Schritt.** Für eine feste Zuordnung sind die Schwerpunkte die optimalen Zentren. -/
theorem J_le_cost (a : ι → Fin k) (c : Fin k → E) : J x a ≤ cost x a c := by
  unfold J
  rw [cost_eq_sum_sqDist, cost_eq_sum_sqDist]
  exact Finset.sum_le_sum (fun j _ => sqDist_mean_le (cluster a j) x (c j))

/-- Die Größe des Suchraums: es gibt genau `k^n` Zuordnungen. -/
theorem card_assignments [DecidableEq ι] : Fintype.card (ι → Fin k) = k ^ Fintype.card ι := by
  simp

/-- **Reduktionssatz.** Es gibt eine Zuordnung `aOpt`, deren Schwerpunkt-Kosten unterhalb der
Kosten *jedes* Paares (Zuordnung, Zentren) liegen. Das kontinuierliche Problem
„finde die besten Zentren“ ist also vollständig gelöst; übrig bleibt eine rein
kombinatorische Suche über endlich viele Zuordnungen. -/
theorem exists_optimal [NeZero k] :
    ∃ aOpt : ι → Fin k, ∀ (a : ι → Fin k) (c : Fin k → E), J x aOpt ≤ cost x a c := by
  classical
  obtain ⟨aOpt, -, h⟩ :=
    (Finset.univ (α := ι → Fin k)).exists_min_image (fun a => J x a) Finset.univ_nonempty
  exact ⟨aOpt, fun a c => (h a (Finset.mem_univ a)).trans (J_le_cost x a c)⟩

/-! ### Lloyds Algorithmus -/

section Lloyd

variable [NeZero k]

/-- Zuordnungsschritt: jeder Punkt geht zum nächstgelegenen Zentrum. -/
noncomputable def nearest (c : Fin k → E) (i : ι) : Fin k :=
  (Finset.univ.exists_min_image (fun j => ‖x i - c j‖ ^ 2) Finset.univ_nonempty).choose

omit [Fintype ι] in
lemma nearest_spec (c : Fin k → E) (i : ι) (j : Fin k) :
    ‖x i - c (nearest x c i)‖ ^ 2 ≤ ‖x i - c j‖ ^ 2 :=
  (Finset.univ.exists_min_image (fun j => ‖x i - c j‖ ^ 2)
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

/-- **Zuordnungsschritt.** Bei festen Zentren ist die Nächste-Zentrum-Zuordnung optimal. -/
theorem cost_nearest_le (c : Fin k → E) (a : ι → Fin k) :
    cost x (nearest x c) c ≤ cost x a c :=
  Finset.sum_le_sum (fun i _ => nearest_spec x c i (a i))

/-- Ein Schritt von Lloyds Algorithmus: Schwerpunkte berechnen, dann neu zuordnen. -/
noncomputable def lloyd (a : ι → Fin k) : ι → Fin k :=
  nearest x (centroids x a)

/-- **Monotonie.** Ein Lloyd-Schritt erhöht die Kosten nie. -/
theorem J_lloyd_le (a : ι → Fin k) : J x (lloyd x a) ≤ J x a :=
  calc J x (lloyd x a) ≤ cost x (lloyd x a) (centroids x a) := J_le_cost x _ _
    _ ≤ cost x a (centroids x a) := cost_nearest_le x _ _
    _ = J x a := rfl

theorem J_iterate_antitone (a₀ : ι → Fin k) :
    Antitone (fun n => J x ((lloyd x)^[n] a₀)) := by
  apply antitone_nat_of_succ_le
  intro n
  simp only [Function.iterate_succ_apply']
  exact J_lloyd_le x _

/-- **Terminierung.** Die Kostenfolge von Lloyds Algorithmus wird nach endlich vielen
Schritten konstant (weil sie monoton fällt und nur endlich viele Werte annehmen kann). -/
theorem lloyd_terminates (a₀ : ι → Fin k) :
    ∃ N, ∀ n, N ≤ n → J x ((lloyd x)^[n] a₀) = J x ((lloyd x)^[N] a₀) := by
  set f : ℕ → ℝ := fun n => J x ((lloyd x)^[n] a₀) with hf
  have hanti : Antitone f := J_iterate_antitone x a₀
  have hfin : (Set.range f).Finite :=
    (Set.finite_range (J x)).subset (by rintro _ ⟨n, rfl⟩; exact ⟨_, rfl⟩)
  have hne : hfin.toFinset.Nonempty := ⟨f 0, hfin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  obtain ⟨N, hN⟩ := hfin.mem_toFinset.mp (hfin.toFinset.min'_mem hne)
  refine ⟨N, fun n hn => le_antisymm (hanti hn) ?_⟩
  change f N ≤ f n
  rw [hN]
  exact Finset.min'_le _ _ (hfin.mem_toFinset.mpr ⟨n, rfl⟩)

end Lloyd

/-! ### Struktur optimaler Clusterungen -/

/-- Wechselt Punkt `i` von seinem Cluster in Cluster `j`, so ändern sich die Kosten
genau um die Differenz der beiden quadrierten Abstände. -/
lemma cost_update [DecidableEq ι] (a : ι → Fin k) (c : Fin k → E) (i : ι) (j : Fin k) :
    cost x (Function.update a i j) c + ‖x i - c (a i)‖ ^ 2
      = cost x a c + ‖x i - c j‖ ^ 2 := by
  unfold cost
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ i' ∈ univ.erase i, ‖x i' - c (Function.update a i j i')‖ ^ 2
      = ∑ i' ∈ univ.erase i, ‖x i' - c (a i')‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun i' hi' => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
  rw [hrest, Function.update_self]
  ring

/-- **Voronoi-Eigenschaft optimaler Clusterungen.** In einer optimalen Clusterung liegt
jeder Punkt mindestens so nah an seinem eigenen Schwerpunkt wie an jedem anderen
Schwerpunkt. (Sonst könnte man den Punkt umhängen und die Kosten echt senken.) -/
theorem optimal_voronoi (a : ι → Fin k) (hopt : ∀ b : ι → Fin k, J x a ≤ J x b)
    (i : ι) (j : Fin k) :
    ‖x i - centroids x a (a i)‖ ^ 2 ≤ ‖x i - centroids x a j‖ ^ 2 := by
  classical
  refine le_of_not_gt (fun h => ?_)
  have h1 := cost_update x a (centroids x a) i j
  have h2 := J_le_cost x (Function.update a i j) (centroids x a)
  have h3 := hopt (Function.update a i j)
  have h4 : J x a = cost x a (centroids x a) := rfl
  linarith

/-- **Varianzzerlegung (Huygens).** Die Gesamtstreuung um den Gesamtschwerpunkt zerfällt in
die K-Means-Kosten (Streuung innerhalb der Cluster) und die gewichtete Streuung der
Clusterschwerpunkte (Streuung zwischen den Clustern). K-Means zu minimieren heißt also,
die Zwischen-Streuung zu maximieren. -/
theorem variance_decomposition (a : ι → Fin k) :
    sqDist univ x (mean univ x)
      = J x a + ∑ j, ((cluster a j).card : ℝ) * ‖centroids x a j - mean univ x‖ ^ 2 := by
  have h := cost_eq_sum_sqDist x a (fun _ => mean univ x)
  have hJ := cost_eq_sum_sqDist x a (centroids x a)
  have hc : cost x a (fun _ => mean univ x) = sqDist univ x (mean univ x) := rfl
  unfold J
  rw [hJ, ← hc, h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => sqDist_eq (cluster a j) x (mean univ x))

end KMeans

/-! ================================================================ -/

/-!
## Teil 3: Geometrie optimaler Clusterungen (Hyperebenen und Schwellen)

* `norm_sub_sq_le_iff`: „näher an `a` als an `b`“ ist eine *lineare* Bedingung
  (ein Halbraum, begrenzt von der Mittelsenkrechten-Hyperebene).
* `two_means_separated`: In jeder optimalen 2-Means-Clusterung sind die beiden Cluster
  durch eine Hyperebene getrennt. Optimale Lösungen findet man also unter den
  *linear trennbaren* 2-Partitionen — und davon gibt es in fester Dimension `d`
  nur polynomiell viele (Cover 1965). Die NP-Schwere von 2-Means stammt daher, dass
  die Dimension mit der Eingabe wächst.
* `one_dim_two_means`: In Dimension 1 sind optimale 2-Means-Cluster zusammenhängende
  Intervalle („Schwellen-Clusterung“). Damit genügt es, die `n - 1` Schnitte der
  sortierten Folge zu prüfen.
-/

open Finset
open scoped InnerProductSpace

namespace KMeans

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- **Mittelsenkrechten-Lemma.** `z` liegt genau dann mindestens so nah an `a` wie an `b`,
wenn `z` in einem bestimmten Halbraum liegt: `2⟪z, b - a⟫ ≤ ‖b‖² - ‖a‖²`. -/
theorem norm_sub_sq_le_iff (z a b : E) :
    ‖z - a‖ ^ 2 ≤ ‖z - b‖ ^ 2 ↔ 2 * ⟪z, b - a⟫_ℝ ≤ ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- In einer optimalen Clusterung liegt jeder Punkt im Halbraum seines Schwerpunkts
bezüglich jedes anderen Schwerpunkts. Die Cluster sind also konvex-polyedrisch
getrennte Voronoi-Zellen. -/
theorem optimal_halfspace {k : ℕ} (x : ι → E) (a : ι → Fin k)
    (hopt : ∀ b : ι → Fin k, J x a ≤ J x b)
    (i : ι) (j : Fin k) :
    2 * ⟪x i, centroids x a j - centroids x a (a i)⟫_ℝ
      ≤ ‖centroids x a j‖ ^ 2 - ‖centroids x a (a i)‖ ^ 2 :=
  (norm_sub_sq_le_iff _ _ _).mp (optimal_voronoi x a hopt i j)

/-- **Hyperebenen-Trennung für 2-Means.** Mit `w = μ₁ - μ₀` und `t = (‖μ₁‖² - ‖μ₀‖²)/2`
liegt jedes Cluster-0-Element im Halbraum `⟪x, w⟫ ≤ t` und jedes Cluster-1-Element im
Halbraum `⟪x, w⟫ ≥ t`. -/
theorem two_means_separated (x : ι → E) (a : ι → Fin 2)
    (hopt : ∀ b : ι → Fin 2, J x a ≤ J x b) :
    (∀ i, a i = 0 →
        ⟪x i, centroids x a 1 - centroids x a 0⟫_ℝ
          ≤ (‖centroids x a 1‖ ^ 2 - ‖centroids x a 0‖ ^ 2) / 2) ∧
    (∀ i, a i = 1 →
        (‖centroids x a 1‖ ^ 2 - ‖centroids x a 0‖ ^ 2) / 2
          ≤ ⟪x i, centroids x a 1 - centroids x a 0⟫_ℝ) := by
  constructor
  · intro i hi
    have h := optimal_halfspace x a hopt i 1
    rw [hi] at h
    linarith
  · intro i hi
    have h := optimal_halfspace x a hopt i 0
    rw [hi] at h
    have h' : ⟪x i, centroids x a 0 - centroids x a 1⟫_ℝ
        = -⟪x i, centroids x a 1 - centroids x a 0⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith

/-- **Eindimensionaler Fall, k = 2.** In jeder optimalen 2-Means-Clusterung reeller Zahlen
liegt (falls die Schwerpunkte verschieden sind) das eine Cluster vollständig links vom
anderen. Die Cluster sind also Intervalle der sortierten Folge. -/
theorem one_dim_two_means (x : ι → ℝ) (a : ι → Fin 2)
    (hopt : ∀ b : ι → Fin 2, J x a ≤ J x b) :
    (∀ i i', a i = 0 → a i' = 1 → x i ≤ x i') ∨
    (∀ i i', a i = 0 → a i' = 1 → x i' ≤ x i) ∨
    centroids x a 0 = centroids x a 1 := by
  rcases lt_trichotomy (centroids x a 0) (centroids x a 1) with hlt | heq | hgt
  · left
    intro i i' hi hi'
    have h1 := optimal_voronoi x a hopt i 1
    have h2 := optimal_voronoi x a hopt i' 0
    rw [hi] at h1
    rw [hi'] at h2
    simp only [Real.norm_eq_abs, sq_abs] at h1 h2
    nlinarith
  · right; right; exact heq
  · right; left
    intro i i' hi hi'
    have h1 := optimal_voronoi x a hopt i 1
    have h2 := optimal_voronoi x a hopt i' 0
    rw [hi] at h1
    rw [hi'] at h2
    simp only [Real.norm_eq_abs, sq_abs] at h1 h2
    nlinarith

end KMeans

/-! ================================================================ -/

/-!
## Teil 4: Verschiedene Mittelpunktsbegriffe

Die Wikipedia-Seite „Mittelpunkte Deutschlands“ nennt mehrere, jeweils gut begründete
Methoden. Jede entspricht einem *Optimierungsproblem* — und damit einer anderen
Clustering-Zielfunktion:

* Schwerpunkt (Gleichgewicht): arithmetisches Mittel, minimiert `∑ (xᵢ - c)²` → k-Means
* Quadrierungs-Methode (2018): (geometrischer) Median, minimiert `∑ |xᵢ - c|` → k-Median
* Extrempunkt- bzw. Rechteckmethode: Mitte der Extremwerte je Achse,
  minimiert `max |xᵢ - c|` je Achse → k-Center (L∞)
* kleinster umschließender Kreis: Umkreismittelpunkt, minimiert `max ‖xᵢ - c‖` → k-Center (L²)

Wir beweisen hier die eindimensionalen Kernaussagen (Median, Spannweitenmitte) sowie die
`d`-dimensionale Extrempunkt-Methode für die Maximumsnorm. Die Optimalität des Mittels
steht bereits in `KMeans.sqDist_mean_le`.
-/

open Finset

namespace KMeans

namespace Center1D

variable {ι : Type*} (s : Finset ι) (x : ι → ℝ)

/-! ### Spannweitenmitte (Extrempunkt-Methode) -/

/-- Mitte zwischen kleinstem und größtem Wert. -/
noncomputable def midrange (hs : s.Nonempty) : ℝ := (s.inf' hs x + s.sup' hs x) / 2

/-- Halbe Spannweite. -/
noncomputable def halfRange (hs : s.Nonempty) : ℝ := (s.sup' hs x - s.inf' hs x) / 2

lemma halfRange_nonneg (hs : s.Nonempty) : 0 ≤ halfRange s x hs := by
  obtain ⟨i, hi⟩ := hs
  have h1 : s.inf' ⟨i, hi⟩ x ≤ x i := Finset.inf'_le x hi
  have h2 : x i ≤ s.sup' ⟨i, hi⟩ x := Finset.le_sup' x hi
  unfold halfRange
  linarith

/-- **Spannweitenmitte ist Minimax-Zentrum.** (1) Alle Punkte liegen höchstens die halbe
Spannweite von der Spannweitenmitte entfernt. (2) Für *jedes* andere Zentrum `c` gibt es
einen Punkt, der mindestens die halbe Spannweite entfernt ist. -/
theorem midrange_minimax (hs : s.Nonempty) :
    (∀ i ∈ s, |x i - midrange s x hs| ≤ halfRange s x hs) ∧
    (∀ c : ℝ, ∃ i ∈ s, halfRange s x hs ≤ |x i - c|) := by
  refine ⟨fun i hi => ?_, fun c => ?_⟩
  · have h1 : s.inf' hs x ≤ x i := Finset.inf'_le x hi
    have h2 : x i ≤ s.sup' hs x := Finset.le_sup' x hi
    unfold midrange halfRange
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨il, hil, hl⟩ := Finset.exists_mem_eq_inf' hs x
    obtain ⟨ih, hih, hh⟩ := Finset.exists_mem_eq_sup' hs x
    unfold halfRange
    by_cases hc : c ≤ midrange s x hs
    · refine ⟨ih, hih, ?_⟩
      have := le_abs_self (x ih - c)
      unfold midrange at hc
      linarith
    · refine ⟨il, hil, ?_⟩
      have := neg_abs_le (x il - c)
      unfold midrange at hc
      rw [not_le] at hc
      linarith

/-! ### Median (Methode der kleinsten Abstandssumme) -/

/-- `m` ist ein Median der Werte `x i` (`i ∈ s`): höchstens die Hälfte liegt echt darüber
und höchstens die Hälfte echt darunter. -/
def IsMedian (m : ℝ) : Prop :=
  (s.filter (fun i => m < x i)).card ≤ (s.filter (fun i => x i ≤ m)).card ∧
  (s.filter (fun i => x i < m)).card ≤ (s.filter (fun i => m ≤ x i)).card

/-- **Der Median minimiert die Summe der Abstände.** -/
theorem median_minimizes (m : ℝ) (hm : IsMedian s x m) (c : ℝ) :
    ∑ i ∈ s, |x i - m| ≤ ∑ i ∈ s, |x i - c| := by
  rcases le_total m c with hmc | hcm
  · -- Fall c ≥ m: Punkte links von m entfernen sich um genau (c - m),
    -- Punkte rechts von m nähern sich um höchstens (c - m).
    have hpt : ∀ i ∈ s,
        |x i - m| + (if x i ≤ m then (c - m) else -(c - m)) ≤ |x i - c| := by
      intro i _
      split_ifs with h
      · rw [abs_of_nonpos (by linarith : x i - m ≤ 0),
          abs_of_nonpos (by linarith : x i - c ≤ 0)]
        linarith
      · have t := abs_sub_abs_le_abs_sub (x i - m) (x i - c)
        have e : x i - m - (x i - c) = c - m := by ring
        rw [e, abs_of_nonneg (by linarith : (0 : ℝ) ≤ c - m)] at t
        linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at hsum
    have hfilt : s.filter (fun i => ¬ x i ≤ m) = s.filter (fun i => m < x i) :=
      Finset.filter_congr (fun i _ => not_le)
    rw [hfilt] at hsum
    have hcard : ((s.filter (fun i => m < x i)).card : ℝ)
        ≤ (s.filter (fun i => x i ≤ m)).card := by exact_mod_cast hm.1
    nlinarith
  · -- Fall c ≤ m: symmetrisch.
    have hpt : ∀ i ∈ s,
        |x i - m| + (if m ≤ x i then (m - c) else -(m - c)) ≤ |x i - c| := by
      intro i _
      split_ifs with h
      · rw [abs_of_nonneg (by linarith : 0 ≤ x i - m),
          abs_of_nonneg (by linarith : 0 ≤ x i - c)]
        linarith
      · have t := abs_sub_abs_le_abs_sub (x i - m) (x i - c)
        have e : x i - m - (x i - c) = -(m - c) := by ring
        rw [e, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ m - c)] at t
        linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at hsum
    have hfilt : s.filter (fun i => ¬ m ≤ x i) = s.filter (fun i => x i < m) :=
      Finset.filter_congr (fun i _ => not_le)
    rw [hfilt] at hsum
    have hcard : ((s.filter (fun i => x i < m)).card : ℝ)
        ≤ (s.filter (fun i => m ≤ x i)).card := by exact_mod_cast hm.2
    nlinarith

end Center1D

/-! ### Die Extrempunkt-Methode in `d` Dimensionen

In Mathlib trägt `Fin d → ℝ` die Maximumsnorm `‖v‖ = maxⱼ |vⱼ|`. Die
„Rechteck-Methode“ (Mitte zwischen nördlichstem und südlichstem bzw. östlichstem und
westlichstem Punkt) liefert genau das Minimax-Zentrum für diese Norm. -/

namespace CenterLinf

variable {ι : Type*} {d : ℕ} (s : Finset ι) (x : ι → (Fin d → ℝ))

/-- Koordinatenweise Spannweitenmitte (Mittelpunkt des umschließenden Rechtecks). -/
noncomputable def boxCenter (hs : s.Nonempty) : Fin d → ℝ :=
  fun j => Center1D.midrange s (fun i => x i j) hs

/-- Größte halbe Kantenlänge des umschließenden Rechtecks. -/
noncomputable def boxRadius [NeZero d] (hs : s.Nonempty) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => Center1D.halfRange s (fun i => x i j) hs)

/-- **Extrempunkt-Methode = Minimax-Zentrum in der Maximumsnorm.** -/
theorem boxCenter_minimax [NeZero d] (hs : s.Nonempty) :
    (∀ i ∈ s, ‖x i - boxCenter s x hs‖ ≤ boxRadius s x hs) ∧
    (∀ c : Fin d → ℝ, ∃ i ∈ s, boxRadius s x hs ≤ ‖x i - c‖) := by
  constructor
  · intro i hi
    have hR : 0 ≤ boxRadius s x hs := by
      have j : Fin d := 0
      exact (Center1D.halfRange_nonneg s (fun i => x i j) hs).trans
        (Finset.le_sup' (fun j => Center1D.halfRange s (fun i => x i j) hs)
          (Finset.mem_univ j))
    rw [pi_norm_le_iff_of_nonneg hR]
    intro j
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact ((Center1D.midrange_minimax s (fun i => x i j) hs).1 i hi).trans
      (Finset.le_sup' (fun j => Center1D.halfRange s (fun i => x i j) hs) (Finset.mem_univ j))
  · intro c
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin d))
      (fun j => Center1D.halfRange s (fun i => x i j) hs)
    obtain ⟨i, hi, hci⟩ := (Center1D.midrange_minimax s (fun i => x i j) hs).2 (c j)
    refine ⟨i, hi, ?_⟩
    have hle : ‖(x i - c) j‖ ≤ ‖x i - c‖ := norm_le_pi_norm (x i - c) j
    rw [Pi.sub_apply, Real.norm_eq_abs] at hle
    unfold boxRadius
    rw [hj]
    exact hci.trans hle

end CenterLinf

end KMeans

/-! ================================================================ -/

/-!
## Teil 6: Ein Beispiel — drei Mittelpunktsbegriffe, drei verschiedene Optima

Die sechs reellen Zahlen `0, 1, 4, 5, 6, 11` sollen in zwei Cluster geteilt werden.
Je nach Mittelpunktsbegriff ist eine *andere* Einteilung die (eindeutig) beste:

* Schwerpunkt  (k-Means,  Summe der Abstandsquadrate):  `{0,1,4,5,6} | {11}`
* Median       (k-Median, Summe der Abstände):          `{0,1} | {4,5,6,11}`
* Spannweitenmitte (k-Center, größter Radius):           `{0,1,4,5} | {6,11}`

Alle Rechnungen sind exakt in `ℚ` und werden vom Lean-Kern durch vollständiges Aufzählen
aller 31 Zweiteilungen geprüft (`decide +kernel`, keine zusätzlichen Axiome).
-/

namespace KMeans.Example

/-- Summe der quadrierten Abstände zum Schwerpunkt. -/
def sse (l : List ℚ) : ℚ :=
  let m := l.sum / l.length
  (l.map fun t => (t - m) ^ 2).sum

/-- Summe der Abstände zum Zentrum `c`. -/
def sadAt (l : List ℚ) (c : ℚ) : ℚ := (l.map fun t => |t - c|).sum

/-- Kleinste Abstandssumme. Ein Median ist stets einer der Datenpunkte, daher genügt das
Minimum über die Datenpunkte als Zentren (vgl. `KMeans.Center1D.median_minimizes`). -/
def sad (l : List ℚ) : ℚ := (l.map (sadAt l)).foldr min (sadAt l (l.headD 0))

/-- Halbe Spannweite = Radius um die Spannweitenmitte. -/
def rad (l : List ℚ) : ℚ := (l.foldr max (l.headD 0) - l.foldr min (l.headD 0)) / 2

def pts : List ℚ := [0, 1, 4, 5, 6, 11]

/-- Zweiteilung: `A` und das Komplement in `pts`. -/
def compl (A : List ℚ) : List ℚ := pts.filter (fun t => decide (t ∉ A))

/-- Zielfunktionen für Zweiteilungen. -/
def kmeans (A : List ℚ) : ℚ := sse A + sse (compl A)
def kmedian (A : List ℚ) : ℚ := sad A + sad (compl A)
def kcenter (A : List ℚ) : ℚ := max (rad A) (rad (compl A))

/-- Alle echten, nichtleeren Teilmengen `A` (jede Zweiteilung kommt zweimal vor). -/
def proper : List (List ℚ) :=
  pts.sublists.filter (fun A => decide (A ≠ [] ∧ A.length < pts.length))

def P_means : List ℚ := [11]
def P_median : List ℚ := [0, 1]
def P_center : List ℚ := [6, 11]

/-- Die drei Zweiteilungen sind paarweise verschieden (auch bis auf Vertauschen der Cluster). -/
theorem three_partitions_distinct :
    P_means ≠ P_median ∧ P_means ≠ compl P_median ∧
    P_means ≠ P_center ∧ P_means ≠ compl P_center ∧
    P_median ≠ P_center ∧ P_median ≠ compl P_center := by
  decide +kernel

/-- Die Kreuztabelle der Kosten (exakt):
```
              k-Means   k-Median   k-Center
P_means        134/5       10          3
P_median        59/2        9        7/2
P_center        59/2       13        5/2
``` -/
theorem cost_table :
    kmeans P_means = 134/5 ∧ kmedian P_means = 10 ∧ kcenter P_means = 3 ∧
    kmeans P_median = 59/2 ∧ kmedian P_median = 9 ∧ kcenter P_median = 7/2 ∧
    kmeans P_center = 59/2 ∧ kmedian P_center = 13 ∧ kcenter P_center = 5/2 := by
  decide +kernel

/-- `P_means` ist die eindeutig beste Zweiteilung für k-Means. -/
theorem means_optimal :
    ∀ A ∈ proper, A ≠ P_means → A ≠ compl P_means → kmeans P_means < kmeans A := by
  decide +kernel

/-- `P_median` ist die eindeutig beste Zweiteilung für die Abstandssumme (k-Median). -/
theorem median_optimal :
    ∀ A ∈ proper, A ≠ P_median → A ≠ compl P_median → kmedian P_median < kmedian A := by
  decide +kernel

/-- `P_center` ist die eindeutig beste Zweiteilung für den größten Radius (k-Center). -/
theorem center_optimal :
    ∀ A ∈ proper, A ≠ P_center → A ≠ compl P_center → kcenter P_center < kcenter A := by
  decide +kernel

/-- Die drei Mittelpunkte der *gesamten* Menge sind verschieden:
Schwerpunkt 9/2, Median (z. B.) 4 bzw. 5, Spannweitenmitte 11/2. -/
theorem three_centers :
    pts.sum / pts.length = 9/2 ∧ sadAt pts 4 = sad pts ∧ sadAt pts 5 = sad pts ∧
    rad pts = 11/2 ∧ (pts.foldr max 0 + pts.foldr min 0) / 2 = 11/2 := by
  decide +kernel

end KMeans.Example

/-! ================================================================ -/

/-!
## Teil 5: Das P-NP-Problem — was ein „Mittelpunkt-Argument“ leisten kann

Mathlib enthält (Stand dieser Arbeit) keine Formalisierung der Klassen P und NP über
Turingmaschinen. Wir arbeiten daher **axiomatisch**: Ein `ComplexityModel` besteht aus
einer Menge von Entscheidungsproblemen („Sprachen“), zwei Teilmengen `P ⊆ NP` und einer
Reduktionsrelation, unter der beide Klassen nach unten abgeschlossen sind. Das reale
Modell (Polynomialzeit-Turingmaschinen, Karp-Reduktionen) erfüllt diese Axiome.

Ergebnisse:
* `P_eq_NP_of_NPHard_mem_P`: Liegt ein NP-schweres Problem in P, so ist P = NP.
* `P_eq_NP_iff`: Für ein NP-vollständiges Problem `B` gilt `P = NP ↔ B ∈ P`.
* `center_argument_inconclusive` (**Unabhängigkeitssatz**): Die strukturellen Fakten, die
  ein Mittelpunkt-Argument liefert — „mit dem Schwerpunkt ist das Problem NP-schwer“,
  „mit einem anderen Mittelpunktsbegriff ist es in P“, „alle Varianten liegen in NP“ —
  sind sowohl mit `P = NP` als auch mit `P ≠ NP` verträglich. Aus ihnen allein kann
  daher keine der beiden Aussagen folgen.
-/

/-- Ein abstraktes Modell der Komplexitätstheorie. -/
structure ComplexityModel where
  /-- Entscheidungsprobleme -/
  Lang : Type
  /-- in Polynomialzeit entscheidbare Probleme -/
  P : Set Lang
  /-- in Polynomialzeit verifizierbare Probleme -/
  NP : Set Lang
  /-- Polynomialzeit-Reduzierbarkeit `red A B` („A ist höchstens so schwer wie B“) -/
  red : Lang → Lang → Prop
  red_refl : ∀ A, red A A
  red_trans : ∀ {A B C}, red A B → red B C → red A C
  P_subset_NP : P ⊆ NP
  P_closed : ∀ {A B}, red A B → B ∈ P → A ∈ P
  NP_closed : ∀ {A B}, red A B → B ∈ NP → A ∈ NP

namespace ComplexityModel

variable (M : ComplexityModel)

/-- `B` ist NP-schwer: jedes NP-Problem reduziert sich auf `B`. -/
def NPHard (B : M.Lang) : Prop := ∀ A ∈ M.NP, M.red A B

/-- `B` ist NP-vollständig. -/
def NPComplete (B : M.Lang) : Prop := B ∈ M.NP ∧ M.NPHard B

/-- **Hauptsatz der NP-Vollständigkeit.** Liegt ein NP-schweres Problem in P, so ist P = NP. -/
theorem P_eq_NP_of_NPHard_mem_P {B : M.Lang} (hB : M.NPHard B) (hP : B ∈ M.P) :
    M.P = M.NP :=
  Set.Subset.antisymm M.P_subset_NP (fun A hA => M.P_closed (hB A hA) hP)

/-- Kontraposition: Ist P ≠ NP, so liegt kein NP-schweres Problem in P. -/
theorem not_mem_P_of_NPHard {B : M.Lang} (hne : M.P ≠ M.NP) (hB : M.NPHard B) :
    B ∉ M.P :=
  fun hP => hne (M.P_eq_NP_of_NPHard_mem_P hB hP)

/-- NP-Schwere überträgt sich entlang von Reduktionen. -/
theorem NPHard_of_red {A B : M.Lang} (hA : M.NPHard A) (h : M.red A B) : M.NPHard B :=
  fun C hC => M.red_trans (hA C hC) h

/-- Für ein NP-vollständiges Problem `B`: `P = NP ↔ B ∈ P`. -/
theorem P_eq_NP_iff {B : M.Lang} (hB : M.NPComplete B) : M.P = M.NP ↔ B ∈ M.P :=
  ⟨fun h => h ▸ hB.1, M.P_eq_NP_of_NPHard_mem_P hB.2⟩

end ComplexityModel

/-! ### Das Mittelpunkt-Argument als formales Schema -/

/-- Eine Familie von Clustering-Problemen, parametrisiert durch einen Mittelpunktsbegriff. -/
structure CenterFamily (M : ComplexityModel) where
  Notion : Type
  problem : Notion → M.Lang

/-- Die Fakten, die ein Mittelpunkt-Argument bereitstellt:
(1) Alle Varianten liegen in NP. (2) Die Schwerpunkt-Variante ist NP-schwer.
(3) Eine andere Variante liegt in P. -/
def CenterFacts (M : ComplexityModel) (F : CenterFamily M) (mean easy : F.Notion) : Prop :=
  (∀ c, F.problem c ∈ M.NP) ∧ M.NPHard (F.problem mean) ∧ F.problem easy ∈ M.P

namespace ToyModels

/-- Modell „getrennt“: `false` = leicht, `true` = schwer; Reduktion = Ordnung auf `Bool`. -/
abbrev separated : ComplexityModel where
  Lang := Bool
  P := {false}
  NP := Set.univ
  red A B := A ≤ B
  red_refl A := le_refl A
  red_trans h₁ h₂ := le_trans h₁ h₂
  P_subset_NP := Set.subset_univ _
  P_closed {A B} h hB := by
    simp only [Set.mem_singleton_iff] at hB ⊢
    subst hB
    revert h; cases A <;> decide
  NP_closed _ _ := Set.mem_univ _

/-- Modell „kollabiert“: alles ist leicht. -/
abbrev collapsed : ComplexityModel where
  Lang := Bool
  P := Set.univ
  NP := Set.univ
  red _ _ := True
  red_refl _ := trivial
  red_trans _ _ := trivial
  P_subset_NP := Set.subset_univ _
  P_closed _ _ := Set.mem_univ _
  NP_closed _ _ := Set.mem_univ _

/-- Zwei Mittelpunktsbegriffe: `true` = Schwerpunkt, `false` = ein „leichter“ Begriff. -/
def fam (M : ComplexityModel) (h : M.Lang = Bool) : CenterFamily M where
  Notion := Bool
  problem c := h ▸ c

end ToyModels

open ToyModels in
/-- **Unabhängigkeitssatz.** Die Fakten eines Mittelpunkt-Arguments entscheiden die
P-NP-Frage nicht: Es gibt Modelle, in denen sie gelten *und* P = NP ist, und Modelle, in
denen sie gelten *und* P ≠ NP ist. Ein Beweis von P = NP oder P ≠ NP muss daher
zusätzliche, spezifische Eigenschaften des realen Berechnungsmodells benutzen
(einen konkreten Algorithmus bzw. eine konkrete untere Schranke). -/
theorem center_argument_inconclusive :
    (∃ (M : ComplexityModel) (F : CenterFamily M) (mean easy : F.Notion),
        CenterFacts M F mean easy ∧ M.P = M.NP) ∧
    (∃ (M : ComplexityModel) (F : CenterFamily M) (mean easy : F.Notion),
        CenterFacts M F mean easy ∧ M.P ≠ M.NP) := by
  constructor
  · refine ⟨collapsed, fam collapsed rfl, true, false, ⟨?_, ?_, ?_⟩, rfl⟩
    · intro c; exact Set.mem_univ _
    · intro A _; trivial
    · exact Set.mem_univ _
  · refine ⟨separated, fam separated rfl, true, false, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro c; exact Set.mem_univ _
    · intro A _
      exact (show ∀ b : Bool, b ≤ true by decide) A
    · change false ∈ ({false} : Set Bool)
      exact Set.mem_singleton _
    · intro h
      have : (true : Bool) ∈ separated.P := by
        rw [h]; exact Set.mem_univ _
      exact absurd this (by change true ∉ ({false} : Set Bool); simp)

/-! ================================================================ -/


/-! ## Teil 7: Axiom-Prüfung

Der Befehl `pruefe_axiome` prüft für jeden genannten Satz, auf welchen Axiomen sein Beweis
beruht. Erlaubt sind nur die drei Standardaxiome von Lean und Mathlib (`propext`,
`Classical.choice`, `Quot.sound`). Ein unbewiesenes Loch (`sorryAx`) oder ein anderes Axiom
führt zu einem Fehler. Ist alles in Ordnung, erscheint genau **eine** Info-Meldung mit der
Zusammenfassung. Diese Meldung ist gewollt und kein Fehler.
-/

open Lean Elab Command in
/-- `pruefe_axiome n₁ n₂ …` prüft, dass die genannten Sätze nur die Standardaxiome
`propext`, `Classical.choice` und `Quot.sound` benutzen, und meldet eine Zusammenfassung. -/
elab "pruefe_axiome " ids:ident* : command => do
  let erlaubt : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut benutzt : Array Name := #[]
  let mut anzahl : Nat := 0
  for id in ids do
    for n in ← liftCoreM <| realizeGlobalConstWithInfos id do
      anzahl := anzahl + 1
      for a in ← collectAxioms n do
        unless erlaubt.contains a do
          throwErrorAt id m!"'{n}' benutzt das nicht erlaubte Axiom '{a}'."
        unless benutzt.contains a do
          benutzt := benutzt.push a
  logInfo m!"Axiom-Prüfung bestanden: {anzahl} Sätze geprüft. Benutzte Axiome: \
    {benutzt.qsort Name.lt |>.toList}. Kein sorryAx."

pruefe_axiome
  KMeans.sqDist_eq KMeans.sqDist_mean_le KMeans.sqDist_eq_min_iff KMeans.mean_map
  KMeans.mean_add_const KMeans.cost_eq_sum_sqDist KMeans.J_le_cost KMeans.card_assignments
  KMeans.exists_optimal KMeans.cost_nearest_le KMeans.J_lloyd_le KMeans.lloyd_terminates
  KMeans.cost_update KMeans.optimal_voronoi KMeans.variance_decomposition
  KMeans.norm_sub_sq_le_iff KMeans.optimal_halfspace KMeans.two_means_separated
  KMeans.one_dim_two_means KMeans.Center1D.midrange_minimax KMeans.Center1D.median_minimizes
  KMeans.CenterLinf.boxCenter_minimax KMeans.Example.three_partitions_distinct
  KMeans.Example.cost_table KMeans.Example.means_optimal KMeans.Example.median_optimal
  KMeans.Example.center_optimal KMeans.Example.three_centers
  ComplexityModel.P_eq_NP_of_NPHard_mem_P ComplexityModel.P_eq_NP_iff
  ComplexityModel.NPHard_of_red ComplexityModel.not_mem_P_of_NPHard
  center_argument_inconclusive
