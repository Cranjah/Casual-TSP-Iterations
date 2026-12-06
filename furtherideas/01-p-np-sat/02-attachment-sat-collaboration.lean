/-
Copyright (c) 2026 Marc-Michel Münch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marc-Michel Münch
-/
import Mathlib

/-!
# SATBeweiskomplexitaet

Beweiskomplexität von SAT am Schubfachprinzip: der Weg von Resolutionsschranken zu P ≠ NP.
Erarbeitet von Marc-Michel Münch mit Claude (Anthropic), Dezember 2026.

WICHTIG: Diese Datei beweist NICHT P ≠ NP. Sie formalisiert eine Kette von Aussagen, an deren
Ende P ≠ NP stünde, und beweist die Glieder, die heute beweisbar sind.

* Teil A – Grundlagen: Literale, Klauseln, KNF, Erfüllbarkeit, die leere Klausel.
* Teil B – 3-SAT: Definition der 3-KNF und der Kernschritt der Reduktion SAT ≤ 3-SAT: Eine
  lange Klausel A ∨ B wird mit einer neuen Variablen y in (A ∨ y) und (¬y ∨ B) geteilt, und
  die Formel bleibt genau dann erfüllbar, wenn sie es vorher war.
* Teil C – Resolution: baumartige Resolutionsbeweise (mit Abschwächung) und ihre Korrektheit.
* Teil D – Entscheidungsbäume (DPLL-Bäume): Korrektheit und das Prover-Delayer-Lemma von
  Pudlák und Impagliazzo: Erzwingt der Delayer p Punkte, so hat der Baum ≥ 2^p Blätter.
* Teil E – Schubfachprinzip PHP(m, n): unerfüllbar für m > n, erfüllbar für m ≤ n, und jede
  baumartige Resolutionswiderlegung von PHP(n+1, n) hat mindestens 2^n Blätter.
* Teil F – Schnittebenen: der Zählkern des kurzen Schnittebenen-Beweises für PHP.
* Teil G – Die Kette (abstrakter Rahmen): Cook und Reckhow (UNSAT ∈ NP genau dann, wenn es ein
  polynomiell beschränktes Beweissystem gibt) und: kein solches Beweissystem ⇒ NP ≠ coNP
  ⇒ P ≠ NP. Polynomialzeit ist hier ein Parameter mit wenigen Abschlusseigenschaften; die
  Kette ist logisch geprüft, über ein konkretes Rechenmodell wird nichts behauptet.
* Teil H – Asymmetrisches Prover-Delayer-Spiel (Beyersdorff, Galesi, Lauria): Jede baumartige
  Resolutionswiderlegung von PHP(2t²+1, 2t²) hat mindestens (t+1)^(t²) Blätter, also
  2^Ω(n log n) statt 2^n.
* Teil I – Allgemeine Resolution: Definition, Korrektheit, Weite. Die Sätze von Haken und von
  Ben-Sasson–Wigderson sind als genaue Aussagen formuliert, aber nicht bewiesen.
* Teil J – Clique-Färbungs-Formeln: Definition und Unerfüllbarkeit (k-Clique, c < k Farben).
  Pudláks Schnittebenen-Schranke ist nicht formalisiert.
* Teil K – Größe und Weite (Ben-Sasson und Wigderson, baumartige Form): Eine baumartige
  Widerlegung mit ≤ 2^d Blättern liefert eine Widerlegung der Weite ≤ w₀ + d; also hat jede
  baumartige Widerlegung mehr als 2^(w − w₀) Blätter, wenn Weite w nicht reicht.
* Teil L – Schnittebenen: Zeilen als ganzzahlige Ungleichungen, Regeln Addition,
  Multiplikation, Division mit Aufrunden; Korrektheit für 0/1-Belegungen und Übersetzung von
  Klauseln in Zeilen (Schnittebenen sind ein korrektes Beweissystem für UNSAT).

Nicht formalisiert (nur als Aussage oder im Text): Hakens Schranke für allgemeine Resolution,
der Größe-Weite-Satz von Ben-Sasson und Wigderson für allgemeine (nicht baumartige)
Resolution, Pudláks Schranke für Schnittebenen, der Satz von Cook und Levin, ein konkretes
Polynomialzeit-Modell.
-/

namespace SATBeweiskomplexitaet

/-! ## Teil A – Grundlagen -/

/-- Ein Literal: eine Variable mit Vorzeichen (`pos = true`: x, `pos = false`: ¬x). -/
structure Literal (V : Type*) where
  /-- die Variable -/
  var : V
  /-- das Vorzeichen -/
  pos : Bool

/-- Eine Klausel ist eine Menge von Literalen, gelesen als Disjunktion. -/
abbrev Klausel (V : Type*) := Set (Literal V)

/-- Eine Formel in konjunktiver Normalform ist eine Menge von Klauseln (Konjunktion). -/
abbrev KNF (V : Type*) := Set (Klausel V)

variable {V : Type*}

/-- Die Belegung σ erfüllt die Klausel C: Ein Literal von C ist wahr. -/
abbrev klauselErfuellt (σ : V → Bool) (C : Klausel V) : Prop :=
  ∃ l ∈ C, σ l.var = l.pos

/-- Die Belegung σ erfüllt die Formel F: Jede Klausel ist erfüllt. -/
abbrev knfErfuellt (σ : V → Bool) (F : KNF V) : Prop :=
  ∀ C ∈ F, klauselErfuellt σ C

/-- F ist erfüllbar. -/
def erfuellbar (F : KNF V) : Prop :=
  ∃ σ : V → Bool, knfErfuellt σ F

/-- Die leere Klausel ist unerfüllbar. -/
theorem leere_klausel (σ : V → Bool) : ¬ klauselErfuellt σ (∅ : Klausel V) := by
  rintro ⟨l, hl, -⟩
  simp at hl

/-! ## Teil B – 3-SAT -/

/-- 3-KNF: Jede Klausel besteht aus höchstens drei Literalen. -/
def IstDreiKNF (F : KNF V) : Prop :=
  ∀ C ∈ F, ∃ a b c : Literal V, C = {a, b, c}

/-- Die Belegung σ, in der die Variable y auf b gesetzt ist. -/
def aendere [DecidableEq V] (σ : V → Bool) (y : V) (b : Bool) : V → Bool :=
  fun w => if w = y then b else σ w

theorem aendere_ungleich [DecidableEq V] (σ : V → Bool) {y w : V} (b : Bool) (h : w ≠ y) :
    aendere σ y b w = σ w := by
  simp [aendere, h]

theorem aendere_selbst [DecidableEq V] (σ : V → Bool) (y : V) : aendere σ y (σ y) = σ := by
  funext w
  by_cases h : w = y
  · subst h
    simp [aendere]
  · simp [aendere, h]

/-- Die Variable y kommt in keiner Klausel von F vor. -/
def frisch (y : V) (F : KNF V) : Prop :=
  ∀ C ∈ F, ∀ l ∈ C, l.var ≠ y

/-- Kommt y in C nicht vor, ändert das Umsetzen von y nichts an der Erfüllung von C. -/
theorem klausel_aendere [DecidableEq V] (σ : V → Bool) (y : V) (b : Bool) (C : Klausel V)
    (hy : ∀ l ∈ C, l.var ≠ y) : klauselErfuellt (aendere σ y b) C ↔ klauselErfuellt σ C := by
  constructor
  · rintro ⟨l, hl, hw⟩
    exact ⟨l, hl, by rwa [aendere_ungleich σ b (hy l hl)] at hw⟩
  · rintro ⟨l, hl, hw⟩
    exact ⟨l, hl, by rw [aendere_ungleich σ b (hy l hl)]; exact hw⟩

/-- **Aufspaltungslemma.** Ist y eine neue Variable, so ist die Klausel A ∨ B genau dann
    erfüllt, wenn sich y so wählen lässt, dass (A ∨ y) und (¬y ∨ B) erfüllt sind. -/
theorem klausel_aufspalten [DecidableEq V] (σ : V → Bool) (A B : Klausel V) (y : V)
    (hy : ∀ l ∈ A ∪ B, l.var ≠ y) :
    klauselErfuellt σ (A ∪ B) ↔
      ∃ b : Bool, klauselErfuellt (aendere σ y b) (insert (Literal.mk y true) A) ∧
        klauselErfuellt (aendere σ y b) (insert (Literal.mk y false) B) := by
  constructor
  · rintro ⟨l, hl, hw⟩
    rcases (Set.mem_union l A B).mp hl with hA | hB
    · refine ⟨false, ⟨l, Set.mem_insert_of_mem _ hA, ?_⟩, ⟨⟨y, false⟩, Set.mem_insert _ _, ?_⟩⟩
      · rw [aendere_ungleich σ false (hy l (Set.mem_union_left B hA))]
        exact hw
      · simp [aendere]
    · refine ⟨true, ⟨⟨y, true⟩, Set.mem_insert _ _, ?_⟩, ⟨l, Set.mem_insert_of_mem _ hB, ?_⟩⟩
      · simp [aendere]
      · rw [aendere_ungleich σ true (hy l (Set.mem_union_right A hB))]
        exact hw
  · rintro ⟨b, ⟨l₁, hl₁, hw₁⟩, ⟨l₂, hl₂, hw₂⟩⟩
    cases b with
    | false =>
      rcases Set.mem_insert_iff.mp hl₁ with h | hA
      · subst h
        simp [aendere] at hw₁
      · refine ⟨l₁, Set.mem_union_left B hA, ?_⟩
        rwa [aendere_ungleich σ false (hy l₁ (Set.mem_union_left B hA))] at hw₁
    | true =>
      rcases Set.mem_insert_iff.mp hl₂ with h | hB
      · subst h
        simp [aendere] at hw₂
      · refine ⟨l₂, Set.mem_union_right A hB, ?_⟩
        rwa [aendere_ungleich σ true (hy l₂ (Set.mem_union_right A hB))] at hw₂

/-- **Kernschritt von SAT ≤ 3-SAT auf Formelebene.** Ersetzt man in F die Klausel A ∨ B durch
    (A ∨ y) und (¬y ∨ B) mit einer neuen Variablen y, bleibt die Erfüllbarkeit erhalten.
    Wiederholt angewandt zerlegt das jede Klausel mit k ≥ 4 Literalen in k − 2 Klauseln mit
    drei Literalen; die Formel wächst dabei nur linear. -/
theorem formel_aufspalten (F : KNF V) (A B : Klausel V) (y : V)
    (hF : frisch y F) (hy : ∀ l ∈ A ∪ B, l.var ≠ y) :
    erfuellbar (insert (A ∪ B) F) ↔
      erfuellbar (insert (insert (Literal.mk y true) A)
        (insert (insert (Literal.mk y false) B) F)) := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨b, h1, h2⟩ := (klausel_aufspalten σ A B y hy).mp (hσ _ (Set.mem_insert _ _))
    refine ⟨aendere σ y b, ?_⟩
    intro C hC
    rcases Set.mem_insert_iff.mp hC with rfl | hC
    · exact h1
    rcases Set.mem_insert_iff.mp hC with rfl | hC
    · exact h2
    exact (klausel_aendere σ y b C (hF C hC)).mpr (hσ C (Set.mem_insert_of_mem _ hC))
  · rintro ⟨τ, hτ⟩
    refine ⟨τ, ?_⟩
    intro C hC
    rcases Set.mem_insert_iff.mp hC with rfl | hC
    · have h1 := hτ _ (Set.mem_insert _ _)
      have h2 := hτ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have e := aendere_selbst τ y
      refine (klausel_aufspalten τ A B y hy).mpr ⟨τ y, ?_, ?_⟩
      · rw [e]
        exact h1
      · rw [e]
        exact h2
    · exact hτ C (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hC))

/-! ## Teil C – Resolution -/

/-- Ein baumartiger Resolutionsbeweis: Blätter sind Ausgangsklauseln, ein innerer Knoten
    resolviert über eine Variable v; jeder Knoten trägt seine Klausel. -/
inductive RBaum (V : Type*) where
  /-- Blatt: eine Ausgangsklausel -/
  | ausgang : Klausel V → RBaum V
  /-- Resolution über v: Klausel, Variable, Teilbeweis mit v, Teilbeweis mit ¬v -/
  | resolviere : Klausel V → V → RBaum V → RBaum V → RBaum V

/-- Die Klausel an der Wurzel. -/
def RBaum.klausel : RBaum V → Klausel V
  | .ausgang C => C
  | .resolviere C _ _ _ => C

/-- Zahl der Blätter. -/
def RBaum.blaetter : RBaum V → ℕ
  | .ausgang _ => 1
  | .resolviere _ _ a b => RBaum.blaetter a + RBaum.blaetter b

/-- Der Beweis ist korrekt für F: Blätter sind Klauseln von F, und jede Knotenklausel enthält
    die Literale des linken Kinds außer v und die des rechten außer ¬v (Resolution mit
    Abschwächung). -/
def RBaum.korrekt (F : KNF V) : RBaum V → Prop
  | .ausgang C => C ∈ F
  | .resolviere C v a b => RBaum.korrekt F a ∧ RBaum.korrekt F b ∧
      (∀ l ∈ RBaum.klausel a, l = ⟨v, true⟩ ∨ l ∈ C) ∧
      (∀ l ∈ RBaum.klausel b, l = ⟨v, false⟩ ∨ l ∈ C)

/-- **Resolution ist korrekt:** Jede erfüllende Belegung von F erfüllt jede abgeleitete Klausel. -/
theorem RBaum.korrekt_folgt (F : KNF V) (σ : V → Bool) (hσ : knfErfuellt σ F) (R : RBaum V)
    (hR : RBaum.korrekt F R) : klauselErfuellt σ (RBaum.klausel R) := by
  induction R with
  | ausgang C => exact hσ C hR
  | resolviere _ v _ _ iha ihb =>
    simp only [RBaum.korrekt] at hR
    obtain ⟨ha, hb, hla, hlb⟩ := hR
    obtain ⟨la, hla_mem, hla_w⟩ := iha ha
    obtain ⟨lb, hlb_mem, hlb_w⟩ := ihb hb
    cases hv : σ v with
    | true =>
      rcases hlb lb hlb_mem with h | h
      · subst h
        simp [hv] at hlb_w
      · exact ⟨lb, h, hlb_w⟩
    | false =>
      rcases hla la hla_mem with h | h
      · subst h
        simp [hv] at hla_w
      · exact ⟨la, h, hla_w⟩

/-- Eine Resolutionswiderlegung (Wurzel = leere Klausel) zeigt die Unerfüllbarkeit. -/
theorem RBaum.widerlegung_unerfuellbar (F : KNF V) (R : RBaum V) (hR : RBaum.korrekt F R)
    (hleer : RBaum.klausel R = ∅) : ¬ erfuellbar F := by
  rintro ⟨σ, hσ⟩
  have h := RBaum.korrekt_folgt F σ hσ R hR
  rw [hleer] at h
  exact leere_klausel σ h

/-! ## Teil D – Entscheidungsbäume (DPLL) und das Prover-Delayer-Lemma -/

/-- Eine partielle Belegung. -/
abbrev Teilbelegung (V : Type*) := V → Option Bool

/-- Die leere partielle Belegung. -/
def leer : Teilbelegung V := fun _ => none

/-- ρ mit der Variable v auf b gesetzt. -/
def setze [DecidableEq V] (ρ : Teilbelegung V) (v : V) (b : Bool) : Teilbelegung V :=
  fun w => if w = v then some b else ρ w

theorem setze_gleich [DecidableEq V] (ρ : Teilbelegung V) (v : V) (b : Bool) :
    setze ρ v b v = some b := by
  simp [setze]

theorem setze_ungleich [DecidableEq V] (ρ : Teilbelegung V) {v w : V} (b : Bool) (h : w ≠ v) :
    setze ρ v b w = ρ w := by
  simp [setze, h]

/-- ρ verletzt die Klausel C: Jedes Literal ist belegt und falsch. -/
abbrev verletzt (ρ : Teilbelegung V) (C : Klausel V) : Prop :=
  ∀ l ∈ C, ρ l.var = some (!l.pos)

/-- Ein Entscheidungsbaum: innere Knoten fragen eine Variable ab (links 0, rechts 1),
    Blätter nennen eine Klausel. -/
inductive Baum (V : Type*) where
  /-- Blatt mit einer Klausel -/
  | blatt : Klausel V → Baum V
  /-- Abfrage der Variable: Teilbaum für 0, Teilbaum für 1 -/
  | knoten : V → Baum V → Baum V → Baum V

/-- Zahl der Blätter. -/
def Baum.blaetter : Baum V → ℕ
  | .blatt _ => 1
  | .knoten _ a b => Baum.blaetter a + Baum.blaetter b

/-- Der Baum widerlegt F ab der partiellen Belegung ρ: Auf jedem mit ρ verträglichen Weg endet
    er in einem Blatt mit einer Klausel von F, die der Weg verletzt. (Das sind genau die
    DPLL-Bäume; ist eine Variable schon belegt, zählt nur der passende Zweig.) -/
def Widerlegt [DecidableEq V] (F : KNF V) : Baum V → Teilbelegung V → Prop
  | .blatt C, ρ => C ∈ F ∧ verletzt ρ C
  | .knoten v a b, ρ =>
    match ρ v with
    | some false => Widerlegt F a ρ
    | some true => Widerlegt F b ρ
    | none => Widerlegt F a (setze ρ v false) ∧ Widerlegt F b (setze ρ v true)

theorem setze_passt [DecidableEq V] {σ : V → Bool} {ρ : Teilbelegung V}
    (hρ : ∀ w b, ρ w = some b → σ w = b) {v : V} {b : Bool} (hv : σ v = b) :
    ∀ w c, setze ρ v b w = some c → σ w = c := by
  intro w c h
  by_cases hw : w = v
  · subst hw
    rw [setze_gleich] at h
    rw [← Option.some.inj h]
    exact hv
  · rw [setze_ungleich ρ b hw] at h
    exact hρ w c h

/-- **DPLL-Bäume sind Beweise:** Widerlegt ein Baum F ab der leeren Belegung, ist F
    unerfüllbar. -/
theorem widerlegt_unerfuellbar [DecidableEq V] (F : KNF V) (T : Baum V)
    (hT : Widerlegt F T leer) : ¬ erfuellbar F := by
  rintro ⟨σ, hσ⟩
  have key : ∀ (T : Baum V) (ρ : Teilbelegung V), (∀ w b, ρ w = some b → σ w = b) →
      Widerlegt F T ρ → False := by
    intro T
    induction T with
    | blatt C =>
      intro ρ hρ hW
      simp only [Widerlegt] at hW
      obtain ⟨hC, hv⟩ := hW
      obtain ⟨⟨x, p⟩, hl, hw⟩ := hσ C hC
      have h2 : σ x = !p := hρ x (!p) (hv ⟨x, p⟩ hl)
      have h3 : p = !p := Eq.trans (Eq.symm hw) h2
      cases p <;> simp at h3
    | knoten v _ _ iha ihb =>
      intro ρ hρ hW
      rcases hv : ρ v with _ | c
      · simp only [Widerlegt, hv] at hW
        cases hσv : σ v
        · exact iha _ (setze_passt hρ hσv) hW.1
        · exact ihb _ (setze_passt hρ hσv) hW.2
      · cases c
        · simp only [Widerlegt, hv] at hW
          exact iha ρ hρ hW
        · simp only [Widerlegt, hv] at hW
          exact ihb ρ hρ hW
  exact key T leer (fun w b h => by simp [leer] at h) hT

/-- Der Weg eines Delayers durch den Baum. Der Delayer antwortet mit `some b` oder überlässt
    die Wahl (`none`) und erhält dafür einen Punkt; der Prover wählt dann den für ihn
    günstigeren Zweig. Der Wert ist die Punktzahl, die der Delayer sicher erreicht. -/
def delayerWert [DecidableEq V] (antwort : Teilbelegung V → V → Option Bool) :
    Baum V → Teilbelegung V → ℕ
  | .blatt _, _ => 0
  | .knoten v a b, ρ =>
    match ρ v with
    | some false => delayerWert antwort a ρ
    | some true => delayerWert antwort b ρ
    | none =>
      match antwort ρ v with
      | some false => delayerWert antwort a (setze ρ v false)
      | some true => delayerWert antwort b (setze ρ v true)
      | none => 1 + min (delayerWert antwort a (setze ρ v false))
          (delayerWert antwort b (setze ρ v true))

theorem zwei_hoch_min_le {x y A B : ℕ} (hx : 2 ^ x ≤ A) (hy : 2 ^ y ≤ B) :
    2 ^ (1 + min x y) ≤ A + B := by
  have h1 : 2 ^ min x y ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) (min_le_left x y)
  have h2 : 2 ^ min x y ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (min_le_right x y)
  rw [pow_add, pow_one, two_mul]
  exact Nat.add_le_add (h1.trans hx) (h2.trans hy)

/-- **Prover-Delayer-Lemma (Pudlák und Impagliazzo).** Für jede Delayer-Strategie hat jeder
    Entscheidungsbaum mindestens 2^(Punkte des Delayers) Blätter. -/
theorem zwei_hoch_wert_le_blaetter [DecidableEq V] (antwort : Teilbelegung V → V → Option Bool)
    (T : Baum V) : ∀ ρ, 2 ^ delayerWert antwort T ρ ≤ Baum.blaetter T := by
  induction T with
  | blatt _ =>
    intro ρ
    simp [delayerWert, Baum.blaetter]
  | knoten v _ _ iha ihb =>
    intro ρ
    rcases hv : ρ v with _ | c
    · rcases ha : antwort ρ v with _ | c'
      · simp only [delayerWert, hv, ha, Baum.blaetter]
        exact zwei_hoch_min_le (iha _) (ihb _)
      · cases c'
        · simp only [delayerWert, hv, ha, Baum.blaetter]
          exact le_trans (iha _) (Nat.le_add_right _ _)
        · simp only [delayerWert, hv, ha, Baum.blaetter]
          exact le_trans (ihb _) (Nat.le_add_left _ _)
    · cases c
      · simp only [delayerWert, hv, Baum.blaetter]
        exact le_trans (iha _) (Nat.le_add_right _ _)
      · simp only [delayerWert, hv, Baum.blaetter]
        exact le_trans (ihb _) (Nat.le_add_left _ _)

/-- Aus jedem baumartigen Resolutionsbeweis wird ein Entscheidungsbaum gleicher Gestalt. -/
def RBaum.alsBaum : RBaum V → Baum V
  | .ausgang C => .blatt C
  | .resolviere _ v a b => .knoten v (RBaum.alsBaum a) (RBaum.alsBaum b)

theorem RBaum.blaetter_alsBaum (R : RBaum V) :
    Baum.blaetter (RBaum.alsBaum R) = RBaum.blaetter R := by
  induction R with
  | ausgang _ => rfl
  | resolviere _ _ _ _ iha ihb =>
    simp [RBaum.alsBaum, Baum.blaetter, RBaum.blaetter, iha, ihb]

/-- Verletzt ρ die Wurzelklausel eines korrekten Resolutionsbeweises, so widerlegt der
    zugehörige Entscheidungsbaum F ab ρ. -/
theorem RBaum.widerlegt_alsBaum [DecidableEq V] (F : KNF V) (R : RBaum V)
    (hR : RBaum.korrekt F R) :
    ∀ ρ : Teilbelegung V, verletzt ρ (RBaum.klausel R) → Widerlegt F (RBaum.alsBaum R) ρ := by
  induction R with
  | ausgang _ =>
    intro ρ hv
    simp only [RBaum.alsBaum, Widerlegt]
    exact ⟨hR, hv⟩
  | resolviere _ v _ _ iha ihb =>
    intro ρ hv
    simp only [RBaum.korrekt] at hR
    obtain ⟨ha, hb, hla, hlb⟩ := hR
    rcases hρv : ρ v with _ | c
    · simp only [RBaum.alsBaum, Widerlegt, hρv]
      refine ⟨iha ha _ ?_, ihb hb _ ?_⟩
      · intro l hl
        rcases hla l hl with rfl | hlC
        · exact setze_gleich ρ v false
        · have hvar : l.var ≠ v := by
            intro e
            have h' := hv l hlC
            rw [e, hρv] at h'
            simp at h'
          rw [setze_ungleich ρ false hvar]
          exact hv l hlC
      · intro l hl
        rcases hlb l hl with rfl | hlC
        · exact setze_gleich ρ v true
        · have hvar : l.var ≠ v := by
            intro e
            have h' := hv l hlC
            rw [e, hρv] at h'
            simp at h'
          rw [setze_ungleich ρ true hvar]
          exact hv l hlC
    · cases c
      · simp only [RBaum.alsBaum, Widerlegt, hρv]
        refine iha ha ρ ?_
        intro l hl
        rcases hla l hl with rfl | hlC
        · exact hρv
        · exact hv l hlC
      · simp only [RBaum.alsBaum, Widerlegt, hρv]
        refine ihb hb ρ ?_
        intro l hl
        rcases hlb l hl with rfl | hlC
        · exact hρv
        · exact hv l hlC

/-! ## Teil E – Das Schubfachprinzip -/

section Schubfach

variable {m n : ℕ}

/-- Variablen x(i, j): Taube i sitzt in Loch j. -/
abbrev SV (m n : ℕ) := Fin m × Fin n

/-- Taubenklausel: Taube i sitzt in mindestens einem Loch. -/
def taubenKlausel (i : Fin m) : Klausel (SV m n) :=
  {l | ∃ j, l = Literal.mk (i, j) true}

/-- Lochklausel: Die Tauben i und k sitzen nicht beide in Loch j. -/
def lochKlausel (i k : Fin m) (j : Fin n) : Klausel (SV m n) :=
  {Literal.mk (i, j) false, Literal.mk (k, j) false}

/-- Die Schubfachformel PHP(m, n). -/
def schubfach (m n : ℕ) : KNF (SV m n) :=
  {C | (∃ i, C = taubenKlausel i) ∨ (∃ i k j, i ≠ k ∧ C = lochKlausel i k j)}

/-- **Schubfachprinzip:** Mehr Tauben als Löcher – PHP(m, n) ist unerfüllbar. -/
theorem schubfach_unerfuellbar (h : n < m) : ¬ erfuellbar (schubfach m n) := by
  rintro ⟨σ, hσ⟩
  have hT : ∀ i : Fin m, ∃ j : Fin n, σ (i, j) = true := by
    intro i
    have hmem : taubenKlausel i ∈ schubfach m n := by
      simp only [schubfach, Set.mem_ofPred_eq]
      exact Or.inl ⟨i, rfl⟩
    obtain ⟨l, hl, hw⟩ := hσ _ hmem
    simp only [taubenKlausel, Set.mem_ofPred_eq] at hl
    obtain ⟨j, rfl⟩ := hl
    exact ⟨j, hw⟩
  choose f hf using hT
  have hinj : Function.Injective f := by
    intro i k hik
    by_contra hne
    have hmem : lochKlausel i k (f i) ∈ schubfach m n := by
      simp only [schubfach, Set.mem_ofPred_eq]
      exact Or.inr ⟨i, k, f i, hne, rfl⟩
    obtain ⟨l, hl, hw⟩ := hσ _ hmem
    simp only [lochKlausel, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl
    · simp [hf i] at hw
    · rw [hik] at hw
      simp [hf k] at hw
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hc
  omega

/-- Höchstens so viele Tauben wie Löcher – PHP(m, n) ist erfüllbar (Taube i in Loch i). -/
theorem schubfach_erfuellbar (h : m ≤ n) : erfuellbar (schubfach m n) := by
  refine ⟨fun v => decide (v.1.val = v.2.val), ?_⟩
  intro C hC
  simp only [schubfach, Set.mem_ofPred_eq] at hC
  rcases hC with ⟨i, rfl⟩ | ⟨i, k, j, hik, rfl⟩
  · have hi : i.val < n := by
      have := i.isLt
      omega
    refine ⟨⟨(i, ⟨i.val, hi⟩), true⟩, by simp [taubenKlausel], ?_⟩
    exact decide_eq_true rfl
  · by_cases hij : i.val = j.val
    · have hkj : ¬ (k.val = j.val) := fun h2 => hik (Fin.ext (by omega))
      refine ⟨⟨(k, j), false⟩, by simp [lochKlausel], ?_⟩
      exact decide_eq_false hkj
    · refine ⟨⟨(i, j), false⟩, by simp [lochKlausel], ?_⟩
      exact decide_eq_false hij

/-- Delayer-Strategie für PHP(n+1, n): Ist Taube i schon zugeordnet oder Loch j schon belegt,
    antwortet er 0; sonst überlässt er die Wahl dem Prover. -/
def phpAntwort (ρ : Teilbelegung (SV (n + 1) n)) : SV (n + 1) n → Option Bool
  | (i, j) =>
    if (∃ j', ρ (i, j') = some true) ∨ (∃ i', ρ (i', j) = some true) then some false
    else none

/-- Die mit 1 belegten Variablen. -/
def einsen (ρ : Teilbelegung (SV m n)) : Finset (SV m n) :=
  Finset.univ.filter (fun v => ρ v = some true)

/-- Invariante entlang des Delayer-Wegs. `Z` sind die Nullen, die der Prover gewählt hat
    (jede brachte dem Delayer einen Punkt). -/
structure Invariante (ρ : Teilbelegung (SV m n)) (Z : Finset (SV m n)) : Prop where
  /-- kein Loch enthält zwei Tauben -/
  loch : ∀ i k j, ρ (i, j) = some true → ρ (k, j) = some true → i = k
  /-- die Einträge von `Z` sind Nullen -/
  null_Z : ∀ v ∈ Z, ρ v = some false
  /-- jede andere Null hat der Delayer gesetzt, weil Taube oder Loch schon vergeben war -/
  null_sonst : ∀ i j, ρ (i, j) = some false → (i, j) ∉ Z →
    (∃ j', ρ (i, j') = some true) ∨ (∃ i', ρ (i', j) = some true)

theorem invariante_leer : Invariante (leer : Teilbelegung (SV m n)) ∅ where
  loch _ _ _ h1 _ := by simp [leer] at h1
  null_Z _ hw := by simp at hw
  null_sonst _ _ h _ := by simp [leer] at h

theorem einsen_nach_null {ρ : Teilbelegung (SV m n)} {v : SV m n} (hv : ρ v = none)
    (w : SV m n) : setze ρ v false w = some true ↔ ρ w = some true := by
  by_cases hw : w = v
  · subst hw
    simp [setze, hv]
  · rw [setze_ungleich ρ false hw]

theorem nullen_nach_eins {ρ : Teilbelegung (SV m n)} {v : SV m n} (hv : ρ v = none)
    (w : SV m n) : setze ρ v true w = some false ↔ ρ w = some false := by
  by_cases hw : w = v
  · subst hw
    simp [setze, hv]
  · rw [setze_ungleich ρ true hw]

theorem einsen_nach_eins {ρ : Teilbelegung (SV m n)} {v w : SV m n} (hv : ρ v = none)
    (hw : ρ w = some true) : setze ρ v true w = some true := by
  have e : w ≠ v := by
    intro e
    rw [e, hv] at hw
    simp at hw
  rw [setze_ungleich ρ true e]
  exact hw

theorem einsen_setze_null {ρ : Teilbelegung (SV m n)} {v : SV m n} (hv : ρ v = none) :
    einsen (setze ρ v false) = einsen ρ := by
  ext w
  simp only [einsen, Finset.mem_filter, Finset.mem_univ, true_and]
  exact einsen_nach_null hv w

theorem einsen_setze_eins {ρ : Teilbelegung (SV m n)} {v : SV m n} :
    einsen (setze ρ v true) = insert v (einsen ρ) := by
  ext w
  simp only [einsen, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases hw : w = v
  · subst hw
    simp [setze]
  · rw [setze_ungleich ρ true hw]
    simp [hw]

/-- Der Delayer antwortet 0: Die Invariante bleibt erhalten. -/
theorem inv_erzwungen {ρ : Teilbelegung (SV m n)} {Z : Finset (SV m n)} {i : Fin m} {j : Fin n}
    (hI : Invariante ρ Z) (hv : ρ (i, j) = none)
    (hf : (∃ j', ρ (i, j') = some true) ∨ (∃ i', ρ (i', j) = some true)) :
    Invariante (setze ρ (i, j) false) Z where
  loch i₁ k₁ j₁ h1 h2 :=
    hI.loch i₁ k₁ j₁ ((einsen_nach_null hv _).mp h1) ((einsen_nach_null hv _).mp h2)
  null_Z w hw := by
    have e : w ≠ (i, j) := by
      intro e
      have h' := hI.null_Z w hw
      rw [e, hv] at h'
      simp at h'
    rw [setze_ungleich ρ false e]
    exact hI.null_Z w hw
  null_sonst i₁ j₁ h hZ := by
    by_cases e : (i₁, j₁) = (i, j)
    · rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rcases hf with ⟨j', hj'⟩ | ⟨i', hi'⟩
      · exact Or.inl ⟨j', (einsen_nach_null hv _).mpr hj'⟩
      · exact Or.inr ⟨i', (einsen_nach_null hv _).mpr hi'⟩
    · rw [setze_ungleich ρ false e] at h
      rcases hI.null_sonst i₁ j₁ h hZ with ⟨j', hj'⟩ | ⟨i', hi'⟩
      · exact Or.inl ⟨j', (einsen_nach_null hv _).mpr hj'⟩
      · exact Or.inr ⟨i', (einsen_nach_null hv _).mpr hi'⟩

/-- Der Prover wählt 0 (Punkt für den Delayer): Die Invariante bleibt erhalten, Z wächst. -/
theorem inv_frei_null {ρ : Teilbelegung (SV m n)} {Z : Finset (SV m n)} {i : Fin m} {j : Fin n}
    (hI : Invariante ρ Z) (hv : ρ (i, j) = none) :
    Invariante (setze ρ (i, j) false) (insert (i, j) Z) where
  loch i₁ k₁ j₁ h1 h2 :=
    hI.loch i₁ k₁ j₁ ((einsen_nach_null hv _).mp h1) ((einsen_nach_null hv _).mp h2)
  null_Z w hw := by
    rcases Finset.mem_insert.mp hw with e | hw
    · rw [e]
      exact setze_gleich ρ (i, j) false
    · have e : w ≠ (i, j) := by
        intro e
        have h' := hI.null_Z w hw
        rw [e, hv] at h'
        simp at h'
      rw [setze_ungleich ρ false e]
      exact hI.null_Z w hw
  null_sonst i₁ j₁ h hZ := by
    have e : (i₁, j₁) ≠ (i, j) := by
      intro e
      apply hZ
      rw [e]
      exact Finset.mem_insert_self _ _
    rw [setze_ungleich ρ false e] at h
    have hZ' : (i₁, j₁) ∉ Z := fun h' => hZ (Finset.mem_insert_of_mem h')
    rcases hI.null_sonst i₁ j₁ h hZ' with ⟨j', hj'⟩ | ⟨i', hi'⟩
    · exact Or.inl ⟨j', (einsen_nach_null hv _).mpr hj'⟩
    · exact Or.inr ⟨i', (einsen_nach_null hv _).mpr hi'⟩

/-- Der Prover wählt 1 (Punkt für den Delayer): Taube und Loch waren frei, die Invariante
    bleibt erhalten. -/
theorem inv_frei_eins {ρ : Teilbelegung (SV m n)} {Z : Finset (SV m n)} {i : Fin m} {j : Fin n}
    (hI : Invariante ρ Z) (hv : ρ (i, j) = none)
    (hf : ¬ ((∃ j', ρ (i, j') = some true) ∨ (∃ i', ρ (i', j) = some true))) :
    Invariante (setze ρ (i, j) true) Z where
  loch i₁ k₁ j₁ h1 h2 := by
    by_cases e1 : (i₁, j₁) = (i, j)
    · by_cases e2 : (k₁, j₁) = (i, j)
      · rw [Prod.mk.injEq] at e1 e2
        exact e1.1.trans e2.1.symm
      · exfalso
        rw [setze_ungleich ρ true e2] at h2
        rw [Prod.mk.injEq] at e1
        rw [e1.2] at h2
        exact hf (Or.inr ⟨k₁, h2⟩)
    · rw [setze_ungleich ρ true e1] at h1
      by_cases e2 : (k₁, j₁) = (i, j)
      · exfalso
        rw [Prod.mk.injEq] at e2
        rw [e2.2] at h1
        exact hf (Or.inr ⟨i₁, h1⟩)
      · rw [setze_ungleich ρ true e2] at h2
        exact hI.loch i₁ k₁ j₁ h1 h2
  null_Z w hw := by
    rw [nullen_nach_eins hv]
    exact hI.null_Z w hw
  null_sonst i₁ j₁ h hZ := by
    rw [nullen_nach_eins hv] at h
    rcases hI.null_sonst i₁ j₁ h hZ with ⟨j', hj'⟩ | ⟨i', hi'⟩
    · exact Or.inl ⟨j', einsen_nach_eins hv hj'⟩
    · exact Or.inr ⟨i', einsen_nach_eins hv hi'⟩

/-- Am Blatt: Ist die Taubenklausel von i verletzt, hat der Delayer mindestens n Punkte
    gesammelt (Nullen aus Z plus Zuordnungen). -/
theorem schubfach_blatt_taube {ρ : Teilbelegung (SV (n + 1) n)} {Z : Finset (SV (n + 1) n)}
    {i : Fin (n + 1)} (hI : Invariante ρ Z) (h0 : ∀ j, ρ (i, j) = some false) :
    n ≤ Z.card + (einsen ρ).card := by
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin n), A = Finset.univ.filter (fun j => (i, j) ∈ Z) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin n), B = Finset.univ.filter (fun j => (i, j) ∉ Z) :=
    ⟨_, rfl⟩
  have hU : n ≤ A.card + B.card := by
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (A ∪ B).card := by
        apply Finset.card_le_card
        intro j _
        rw [hA, hB, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hj : (i, j) ∈ Z
        · exact Or.inl ⟨Finset.mem_univ _, hj⟩
        · exact Or.inr ⟨Finset.mem_univ _, hj⟩
      _ ≤ A.card + B.card := Finset.card_union_le A B
  have hAZ : A.card ≤ Z.card := by
    have hinj : Function.Injective (fun j : Fin n => (i, j)) :=
      fun j₁ j₂ h => (Prod.mk.inj h).2
    rw [← Finset.card_image_of_injective A hinj]
    apply Finset.card_le_card
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    rw [hA, Finset.mem_filter] at hj
    exact hj.2
  have hBM : B.card ≤ (einsen ρ).card := by
    calc B.card ≤ ((einsen ρ).image Prod.snd).card := by
          apply Finset.card_le_card
          intro j hj
          rw [hB, Finset.mem_filter] at hj
          rcases hI.null_sonst i j (h0 j) hj.2 with ⟨j', hj'⟩ | ⟨i', hi'⟩
          · rw [h0 j'] at hj'
            simp at hj'
          · rw [Finset.mem_image]
            exact ⟨(i', j), by simp [einsen, hi'], rfl⟩
      _ ≤ (einsen ρ).card := Finset.card_image_le
  omega

/-- **Kern der unteren Schranke:** Entlang jedes Entscheidungsbaums, der PHP(n+1, n) widerlegt,
    sammelt der Delayer mit den schon erreichten Punkten (|Z| + Zuordnungen) mindestens n. -/
theorem schubfach_delayer (T : Baum (SV (n + 1) n)) :
    ∀ (ρ : Teilbelegung (SV (n + 1) n)) (Z : Finset (SV (n + 1) n)),
      Widerlegt (schubfach (n + 1) n) T ρ → Invariante ρ Z →
      n ≤ delayerWert phpAntwort T ρ + Z.card + (einsen ρ).card := by
  induction T with
  | blatt _ =>
    intro ρ Z hW hI
    simp only [Widerlegt] at hW
    obtain ⟨hC, hv⟩ := hW
    simp only [delayerWert, zero_add]
    simp only [schubfach, Set.mem_ofPred_eq] at hC
    rcases hC with ⟨i, rfl⟩ | ⟨i, k, j, hik, rfl⟩
    · exact schubfach_blatt_taube hI (fun j => hv ⟨(i, j), true⟩ (by simp [taubenKlausel]))
    · exfalso
      exact hik (hI.loch i k j (hv ⟨(i, j), false⟩ (by simp [lochKlausel]))
        (hv ⟨(k, j), false⟩ (by simp [lochKlausel])))
  | knoten v _ _ iha ihb =>
    intro ρ Z hW hI
    obtain ⟨i, j⟩ := v
    rcases hv : ρ (i, j) with _ | c
    · simp only [Widerlegt, hv] at hW
      obtain ⟨hWa, hWb⟩ := hW
      have hZ : (i, j) ∉ Z := by
        intro h
        have h' := hI.null_Z _ h
        rw [hv] at h'
        simp at h'
      have hM : (i, j) ∉ einsen ρ := by simp [einsen, hv]
      by_cases hf : (∃ j', ρ (i, j') = some true) ∨ (∃ i', ρ (i', j) = some true)
      · have ha : phpAntwort ρ (i, j) = some false := by
          simp only [phpAntwort, hf, ↓reduceIte]
        simp only [delayerWert, hv, ha]
        have h := iha _ Z hWa (inv_erzwungen hI hv hf)
        rw [einsen_setze_null hv] at h
        exact h
      · have ha : phpAntwort ρ (i, j) = none := by
          simp only [phpAntwort, hf, ↓reduceIte]
        simp only [delayerWert, hv, ha]
        have h0 := iha _ (insert (i, j) Z) hWa (inv_frei_null hI hv)
        have h1 := ihb _ Z hWb (inv_frei_eins hI hv hf)
        rw [einsen_setze_null hv, Finset.card_insert_eq_ite] at h0
        rw [einsen_setze_eins, Finset.card_insert_eq_ite] at h1
        simp only [hZ, hM, ↓reduceIte] at h0 h1
        omega
    · cases c
      · simp only [Widerlegt, hv] at hW
        simp only [delayerWert, hv]
        exact iha ρ Z hW hI
      · simp only [Widerlegt, hv] at hW
        simp only [delayerWert, hv]
        exact ihb ρ Z hW hI

/-- **Untere Schranke für DPLL-Bäume:** Jeder Entscheidungsbaum, der PHP(n+1, n) widerlegt,
    hat mindestens 2^n Blätter. -/
theorem schubfach_entscheidungsbaum (n : ℕ) (T : Baum (SV (n + 1) n))
    (hT : Widerlegt (schubfach (n + 1) n) T leer) : 2 ^ n ≤ Baum.blaetter T := by
  have h := schubfach_delayer T leer ∅ hT invariante_leer
  have he : einsen (leer : Teilbelegung (SV (n + 1) n)) = ∅ := by
    ext w
    simp [einsen, leer]
  rw [he] at h
  simp only [Finset.card_empty, add_zero] at h
  exact le_trans (Nat.pow_le_pow_right (by norm_num) h)
    (zwei_hoch_wert_le_blaetter phpAntwort T leer)

/-- **Untere Schranke für baumartige Resolution:** Jede baumartige Resolutionswiderlegung von
    PHP(n+1, n) hat mindestens 2^n Blätter, obwohl die Formel nur (n+1) + n·(n+1)·n/2
    Klauseln hat. -/
theorem schubfach_baumresolution (n : ℕ) (R : RBaum (SV (n + 1) n))
    (hR : RBaum.korrekt (schubfach (n + 1) n) R) (hleer : RBaum.klausel R = ∅) :
    2 ^ n ≤ RBaum.blaetter R := by
  rw [← RBaum.blaetter_alsBaum]
  apply schubfach_entscheidungsbaum
  apply RBaum.widerlegt_alsBaum _ R hR
  rw [hleer]
  intro l hl
  simp at hl

end Schubfach

/-! ## Teil F – Schnittebenen: der Zählkern

Im Beweissystem der Schnittebenen folgt aus den Lochklauseln Σ_i x[i,j] ≤ 1 (Rundungsschritt,
hier in der 0/1-Form `paarweise_zu_summe`), dann durch Summieren über alle Löcher und Tauben der
Widerspruch n + 1 ≤ n (`schubfach_zaehlen`). Das sind polynomiell viele Zeilen, während
baumartige Resolution 2^n Blätter braucht (Teil E). -/

/-- Rundungsschritt in 0/1-Form: Ist jede Paarsumme höchstens 1, so auch die Gesamtsumme. -/
theorem paarweise_zu_summe {m : ℕ} (x : Fin m → ℕ) (h01 : ∀ i, x i ≤ 1)
    (hpaar : ∀ i k, i ≠ k → x i + x k ≤ 1) : ∑ i, x i ≤ 1 := by
  by_cases h : ∃ i, x i = 1
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact h01 i
    · intro k _ hki
      have := hpaar i k (Ne.symm hki)
      omega
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  · have h0 : ∀ i, x i = 0 := by
      intro i
      have h1 := h01 i
      have h2 : x i ≠ 1 := fun h' => h ⟨i, h'⟩
      omega
    simp [h0]

/-- Doppeltes Abzählen: Sitzt jede der m Tauben in mindestens einem und jedes der n Löcher hat
    höchstens eine Taube, so ist m ≤ n. -/
theorem schubfach_zaehlen {m n : ℕ} (x : Fin m → Fin n → ℕ)
    (htaube : ∀ i, 1 ≤ ∑ j, x i j) (hloch : ∀ j, ∑ i, x i j ≤ 1) : m ≤ n := by
  calc m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i, ∑ j, x i j := Finset.sum_le_sum (fun i _ => htaube i)
    _ = ∑ j, ∑ i, x i j := Finset.sum_comm
    _ ≤ ∑ _j : Fin n, 1 := Finset.sum_le_sum (fun j _ => hloch j)
    _ = n := by simp

/-! ## Teil G – Die Kette bis P ≠ NP (abstrakter Rahmen)

Komplexitätsklassen über Wörtern vom Typ `W`. Was „effizient“ und „polynomiell“ heißt, ist ein
Parameter; gefordert werden nur die Abschlusseigenschaften, die die Beweise benutzen. NP ist in
der üblichen äquivalenten Form definiert: Der Prüfer akzeptiert nur Ja-Instanzen, und jede
Ja-Instanz hat einen kurzen Zeugen. -/

/-- Abstrakter Rahmen für P, NP und coNP. -/
structure Rahmen (W : Type*) where
  /-- Länge eines Wortes -/
  laenge : W → ℕ
  /-- zulässige (polynomielle) Längenschranken -/
  polynom : (ℕ → ℕ) → Prop
  /-- effiziente Prüfer (Eingabe, Zeuge) -/
  pruefer : (W → W → Bool) → Prop
  /-- effiziente Entscheider -/
  entscheider : (W → Bool) → Prop
  /-- ein Wort der Länge 0 -/
  leeresWort : W
  /-- das leere Wort hat Länge 0 -/
  laenge_leer : laenge leeresWort = 0
  /-- die Nullschranke ist zulässig -/
  polynom_null : polynom (fun _ => 0)
  /-- die Verneinung eines effizienten Entscheiders ist effizient -/
  entscheider_nicht : ∀ d, entscheider d → entscheider (fun x => !d x)
  /-- ein effizienter Entscheider ist ein effizienter Prüfer, der den Zeugen ignoriert -/
  entscheider_pruefer : ∀ d, entscheider d → pruefer (fun x _ => d x)

variable {W : Type*}

/-- L liegt in P. -/
def Rahmen.P (R : Rahmen W) (L : W → Prop) : Prop :=
  ∃ d, R.entscheider d ∧ ∀ x, L x ↔ d x = true

/-- L liegt in NP. -/
def Rahmen.NP (R : Rahmen W) (L : W → Prop) : Prop :=
  ∃ Q p, R.pruefer Q ∧ R.polynom p ∧ (∀ x w, Q x w = true → L x) ∧
    ∀ x, L x → ∃ w, R.laenge w ≤ p (R.laenge x) ∧ Q x w = true

/-- L liegt in coNP. -/
def Rahmen.coNP (R : Rahmen W) (L : W → Prop) : Prop :=
  R.NP (fun x => ¬ L x)

theorem Rahmen.P_teil_NP (R : Rahmen W) {L : W → Prop} (h : R.P L) : R.NP L := by
  obtain ⟨d, hd, hL⟩ := h
  refine ⟨fun x _ => d x, fun _ => 0, R.entscheider_pruefer d hd, R.polynom_null, ?_, ?_⟩
  · intro x _ hx
    exact (hL x).mpr hx
  · intro x hx
    exact ⟨R.leeresWort, le_of_eq R.laenge_leer, (hL x).mp hx⟩

theorem Rahmen.P_komplement (R : Rahmen W) {L : W → Prop} (h : R.P L) :
    R.P (fun x => ¬ L x) := by
  obtain ⟨d, hd, hL⟩ := h
  have key : ∀ x, ¬ L x ↔ (!d x) = true := by
    intro x
    rw [hL x]
    cases d x <;> simp
  exact ⟨fun x => !d x, R.entscheider_nicht d hd, key⟩

/-- P = NP ⇒ NP = coNP. Gleichwertig: NP ≠ coNP ⇒ P ≠ NP. -/
theorem Rahmen.NP_gleich_coNP (R : Rahmen W) (h : ∀ L, R.NP L → R.P L) (L : W → Prop) :
    R.NP L ↔ R.coNP L := by
  constructor
  · intro hL
    exact R.P_teil_NP (R.P_komplement (h L hL))
  · intro hL
    have h1 : R.P (fun x => ¬ ¬ L x) := R.P_komplement (h (fun x => ¬ L x) hL)
    have h2 : (fun x => ¬ ¬ L x) = L := by
      funext x
      simp
    rw [h2] at h1
    exact R.P_teil_NP h1

/-- Ein Beweissystem für U: Der Prüfer akzeptiert nur Elemente von U, und jedes Element von U
    hat einen Beweis. -/
def Rahmen.Beweissystem (R : Rahmen W) (U : W → Prop) (Q : W → W → Bool) : Prop :=
  R.pruefer Q ∧ (∀ x bw, Q x bw = true → U x) ∧ ∀ x, U x → ∃ bw, Q x bw = true

/-- Das Beweissystem ist polynomiell beschränkt: Jedes Element von U hat einen kurzen Beweis. -/
def Rahmen.polynomiellBeschraenkt (R : Rahmen W) (U : W → Prop) (Q : W → W → Bool) : Prop :=
  ∃ p, R.polynom p ∧ ∀ x, U x → ∃ bw, R.laenge bw ≤ p (R.laenge x) ∧ Q x bw = true

/-- **Cook und Reckhow:** U ∈ NP genau dann, wenn es ein polynomiell beschränktes
    Beweissystem für U gibt. -/
theorem Rahmen.cook_reckhow (R : Rahmen W) (U : W → Prop) :
    R.NP U ↔ ∃ Q, R.Beweissystem U Q ∧ R.polynomiellBeschraenkt U Q := by
  constructor
  · rintro ⟨Q, p, hQ, hp, hkorrekt, hvoll⟩
    refine ⟨Q, ⟨hQ, hkorrekt, fun x hx => ?_⟩, p, hp, hvoll⟩
    obtain ⟨bw, -, hbw⟩ := hvoll x hx
    exact ⟨bw, hbw⟩
  · rintro ⟨Q, ⟨hQ, hkorrekt, -⟩, p, hp, hvoll⟩
    exact ⟨Q, p, hQ, hp, hkorrekt, hvoll⟩

/-- **Die Kette:** Liegt SAT in NP und hat UNSAT kein polynomiell beschränktes Beweissystem,
    dann ist SAT nicht in coNP (NP ≠ coNP), und SAT liegt nicht in P (P ≠ NP). Teil E zeigt
    das Gegenstück für ein einzelnes Beweissystem (baumartige Resolution) und eine einzelne
    Formelfamilie; Teil F zeigt, dass dieselbe Familie für Schnittebenen leicht ist. -/
theorem Rahmen.kette (R : Rahmen W) (SAT : W → Prop) (hSAT : R.NP SAT)
    (hkein : ∀ Q, R.Beweissystem (fun x => ¬ SAT x) Q →
      ¬ R.polynomiellBeschraenkt (fun x => ¬ SAT x) Q) :
    ¬ R.coNP SAT ∧ ∃ L, R.NP L ∧ ¬ R.P L := by
  have hNPc : ¬ R.coNP SAT := by
    intro h
    obtain ⟨Q, hQ, hb⟩ := (R.cook_reckhow (fun x => ¬ SAT x)).mp h
    exact hkein Q hQ hb
  refine ⟨hNPc, SAT, hSAT, fun hP => hNPc ?_⟩
  exact R.P_teil_NP (R.P_komplement hP)

/-! ## Teil H – Asymmetrisches Prover-Delayer-Spiel: 2^Ω(n log n) für baumartige Resolution

Nach Beyersdorff, Galesi und Lauria (2010). Der Delayer gibt dem Prover die Wahl mit Gewichten:
Wählt der Prover 0, erhält der Delayer den Faktor (t+1)/t, wählt er 1, den Faktor t+1
(es gilt t/(t+1) + 1/(t+1) = 1). Hat eine Zeile schon k ≥ t² vom Prover gesetzte Nullen, setzt
der Delayer selbst eine 1. Die Buchführung läuft über das Potential
(t+1)^(n-k) · t^|Z| ≤ (t+1)^(|Z| + #Einsen) · Blätter, alles in natürlichen Zahlen. -/

section SchubfachAsym

variable {m n : ℕ}

/-- Die Elemente von Z in Zeile i (Taube i). -/
def zeile (Z : Finset (SV m n)) (i : Fin m) : Finset (SV m n) :=
  Z.filter (fun v => v.1 = i)

theorem karte_teilen {α : Type*} (Z : Finset α) (p : α → Prop)
    [DecidablePred p] : (Z.filter p).card + (Z.filter (fun v => ¬ p v)).card = Z.card := by
  classical
  have hu : Z.filter p ∪ Z.filter (fun v => ¬ p v) = Z := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hv : p v <;> simp [hv]
  have hi : Z.filter p ∩ Z.filter (fun v => ¬ p v) = ∅ := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter]
    by_cases hv : p v <;> simp [hv]
  have h := Finset.card_union_add_card_inter (Z.filter p) (Z.filter (fun v => ¬ p v))
  rw [hu, hi, Finset.card_empty] at h
  omega

theorem zeile_teilen (Z : Finset (SV m n)) (i : Fin m) :
    (zeile Z i).card + (Z.filter (fun v => ¬ v.1 = i)).card = Z.card :=
  karte_teilen Z (fun v => v.1 = i)

/-- Bernoulli in natürlichen Zahlen: t^r · (t + r) ≤ (t+1)^r · t. -/
theorem bernoulli_nat (t : ℕ) : ∀ r : ℕ, t ^ r * (t + r) ≤ (t + 1) ^ r * t := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_left (t + 1) ih, Nat.zero_le (t ^ r * r)]

/-- Schlüsselungleichung: Für r ≥ t² ist (t+1) · t^r ≤ (t+1)^r, d. h. k Nullen zu je (t+1)/t
    wiegen mindestens eine 1 zu t+1 auf. -/
theorem schluessel (t r : ℕ) (ht : 1 ≤ t) (hr : t * t ≤ r) : (t + 1) * t ^ r ≤ (t + 1) ^ r := by
  have hb := bernoulli_nat t r
  have h1 : t ^ r * (t + t * t) ≤ (t + 1) ^ r * t :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hr t)) hb
  have h2 : t * ((t + 1) * t ^ r) ≤ t * (t + 1) ^ r := by nlinarith [h1]
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- Rechenschritt, wenn der Prover wählt (beide Teilbäume zählen). -/
theorem fall_beide (t N z e La Lb : ℕ) (h0 : N * t ^ (z + 1) ≤ (t + 1) ^ (z + 1 + e) * La)
    (h1 : N * t ^ z ≤ (t + 1) ^ (z + (e + 1)) * Lb) :
    N * t ^ z ≤ (t + 1) ^ (z + e) * (La + Lb) := by
  have e1 : N * t ^ (z + 1) = N * t ^ z * t := by ring
  have e2 : (t + 1) ^ (z + 1 + e) = (t + 1) ^ (z + e) * (t + 1) := by ring
  have e3 : (t + 1) ^ (z + (e + 1)) = (t + 1) ^ (z + e) * (t + 1) := by ring
  rw [e1, e2] at h0
  rw [e3] at h1
  have h2 : (t + 1) * (N * t ^ z) ≤ (t + 1) * ((t + 1) ^ (z + e) * (La + Lb)) := by
    nlinarith [h0, h1]
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- Rechenschritt, wenn der Delayer nach k Prover-Nullen eine 1 setzt. -/
theorem fall_regel2 (t r z' e N La Lb : ℕ) (hkey : (t + 1) * t ^ r ≤ (t + 1) ^ r)
    (h : N * t ^ z' ≤ (t + 1) ^ (z' + (e + 1)) * Lb) :
    N * t ^ (r + z') ≤ (t + 1) ^ (r + z' + e) * (La + Lb) := by
  have e1 : (t + 1) ^ (z' + (e + 1)) = (t + 1) ^ (z' + e) * (t + 1) := by ring
  rw [e1] at h
  have h1 : N * t ^ z' * t ^ r ≤ (t + 1) ^ (z' + e) * (t + 1) * Lb * t ^ r :=
    Nat.mul_le_mul_right _ h
  have h2 : (t + 1) ^ (z' + e) * (t + 1) * Lb * t ^ r ≤ (t + 1) ^ (z' + e) * (t + 1) ^ r * Lb := by
    have h3 := Nat.mul_le_mul_left ((t + 1) ^ (z' + e) * Lb) hkey
    calc (t + 1) ^ (z' + e) * (t + 1) * Lb * t ^ r
        = (t + 1) ^ (z' + e) * Lb * ((t + 1) * t ^ r) := by ring
      _ ≤ (t + 1) ^ (z' + e) * Lb * (t + 1) ^ r := h3
      _ = (t + 1) ^ (z' + e) * (t + 1) ^ r * Lb := by ring
  calc N * t ^ (r + z') = N * t ^ z' * t ^ r := by ring
    _ ≤ (t + 1) ^ (z' + e) * (t + 1) ^ r * Lb := le_trans h1 h2
    _ ≤ (t + 1) ^ (z' + e) * (t + 1) ^ r * (La + Lb) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ = (t + 1) ^ (r + z' + e) * (La + Lb) := by ring

/-- Rechenschritt am Blatt: Mindestens n − k Einsen genügen. -/
theorem blatt_potential (t z e n k : ℕ) (he : n - k ≤ e) :
    (t + 1) ^ (n - k) * t ^ z ≤ (t + 1) ^ (z + e) := by
  calc (t + 1) ^ (n - k) * t ^ z ≤ (t + 1) ^ e * (t + 1) ^ z :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he)
          (Nat.pow_le_pow_left (by omega) z)
    _ = (t + 1) ^ (z + e) := by ring

/-- Invariante für das asymmetrische Spiel: die Invariante aus Teil E und höchstens k vom
    Prover gesetzte Nullen je Zeile. -/
structure InvB (k : ℕ) (ρ : Teilbelegung (SV m n)) (Z : Finset (SV m n)) : Prop where
  /-- die Invariante aus Teil E -/
  basis : Invariante ρ Z
  /-- höchstens k Prover-Nullen je Zeile -/
  zeile_klein : ∀ i, (zeile Z i).card ≤ k

theorem invB_leer (k : ℕ) : InvB k (leer : Teilbelegung (SV m n)) ∅ :=
  ⟨invariante_leer, fun _ => by simp [zeile]⟩

theorem zeile_einfuegen {k : ℕ} {Z : Finset (SV m n)} {i : Fin m} {j : Fin n}
    (hk : ∀ i', (zeile Z i').card ≤ k) (hi : (zeile Z i).card < k) (i' : Fin m) :
    (zeile (insert (i, j) Z) i').card ≤ k := by
  by_cases e : i = i'
  · rw [← e]
    calc (zeile (insert (i, j) Z) i).card ≤ (insert (i, j) (zeile Z i)).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [zeile, Finset.mem_filter, Finset.mem_insert] at hw ⊢
          rcases hw with ⟨rfl | hw, h⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hw, h⟩
      _ ≤ (zeile Z i).card + 1 := Finset.card_insert_le _ _
      _ ≤ k := by omega
  · refine le_trans (Finset.card_le_card ?_) (hk i')
    intro w hw
    simp only [zeile, Finset.mem_filter, Finset.mem_insert] at hw ⊢
    rcases hw with ⟨rfl | hw, h⟩
    · exact absurd h e
    · exact ⟨hw, h⟩

theorem zeile_filter_le {k : ℕ} {Z : Finset (SV m n)} (hk : ∀ i', (zeile Z i').card ≤ k)
    (i : Fin m) (i' : Fin m) : (zeile (Z.filter (fun v => ¬ v.1 = i)) i').card ≤ k := by
  refine le_trans (Finset.card_le_card ?_) (hk i')
  intro w hw
  simp only [zeile, Finset.mem_filter] at hw ⊢
  exact ⟨hw.1.1, hw.2⟩

/-- Der Delayer setzt eine 1, nachdem der Prover in Zeile i genug Nullen gesetzt hat. Die
    Nullen dieser Zeile werden aus Z entfernt: Sie sind durch die neue 1 begründet. -/
theorem inv_regel2 {ρ : Teilbelegung (SV m n)} {Z : Finset (SV m n)} {i : Fin m} {j : Fin n}
    (hI : Invariante ρ Z) (hv : ρ (i, j) = none)
    (hf : ¬ ((∃ j', ρ (i, j') = some true) ∨ (∃ i', ρ (i', j) = some true))) :
    Invariante (setze ρ (i, j) true) (Z.filter (fun v => ¬ v.1 = i)) where
  loch := (inv_frei_eins hI hv hf).loch
  null_Z w hw := by
    rw [Finset.mem_filter] at hw
    rw [nullen_nach_eins hv]
    exact hI.null_Z w hw.1
  null_sonst i₁ j₁ h hZ := by
    rw [nullen_nach_eins hv] at h
    by_cases e : i₁ = i
    · rw [e]
      exact Or.inl ⟨j, setze_gleich ρ (i, j) true⟩
    · have hZ' : (i₁, j₁) ∉ Z := fun h' => hZ (Finset.mem_filter.mpr ⟨h', e⟩)
      rcases hI.null_sonst i₁ j₁ h hZ' with ⟨j', hj'⟩ | ⟨i', hi'⟩
      · exact Or.inl ⟨j', einsen_nach_eins hv hj'⟩
      · exact Or.inr ⟨i', einsen_nach_eins hv hi'⟩

/-- Am Blatt: Ist die Taubenklausel von i verletzt, gibt es mindestens n − k Einsen. -/
theorem blatt_zeile {k : ℕ} {ρ : Teilbelegung (SV m n)} {Z : Finset (SV m n)} {i : Fin m}
    (hI : InvB k ρ Z) (h0 : ∀ j, ρ (i, j) = some false) : n ≤ k + (einsen ρ).card := by
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin n), A = Finset.univ.filter (fun j => (i, j) ∈ Z) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin n), B = Finset.univ.filter (fun j => (i, j) ∉ Z) :=
    ⟨_, rfl⟩
  have hU : n ≤ A.card + B.card := by
    calc n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (A ∪ B).card := by
        apply Finset.card_le_card
        intro j _
        rw [hA, hB, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hj : (i, j) ∈ Z
        · exact Or.inl ⟨Finset.mem_univ _, hj⟩
        · exact Or.inr ⟨Finset.mem_univ _, hj⟩
      _ ≤ A.card + B.card := Finset.card_union_le A B
  have hAk : A.card ≤ k := by
    have hinj : Function.Injective (fun j : Fin n => (i, j)) :=
      fun j₁ j₂ h => (Prod.mk.inj h).2
    rw [← Finset.card_image_of_injective A hinj]
    refine le_trans (Finset.card_le_card ?_) (hI.zeile_klein i)
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    rw [hA, Finset.mem_filter] at hj
    exact Finset.mem_filter.mpr ⟨hj.2, rfl⟩
  have hBM : B.card ≤ (einsen ρ).card := by
    calc B.card ≤ ((einsen ρ).image Prod.snd).card := by
          apply Finset.card_le_card
          intro j hj
          rw [hB, Finset.mem_filter] at hj
          rcases hI.basis.null_sonst i j (h0 j) hj.2 with ⟨j', hj'⟩ | ⟨i', hi'⟩
          · rw [h0 j'] at hj'
            simp at hj'
          · rw [Finset.mem_image]
            exact ⟨(i', j), by simp [einsen, hi'], rfl⟩
      _ ≤ (einsen ρ).card := Finset.card_image_le
  omega

/-- **Kern der Schranke 2^Ω(n log n).** Für t ≥ 1 und k ≥ t² gilt entlang jedes
    Entscheidungsbaums, der PHP(n+1, n) widerlegt, die Potentialungleichung. -/
theorem schubfach_asym_kern (t k : ℕ) (ht : 1 ≤ t) (hk : t * t ≤ k) (T : Baum (SV (n + 1) n)) :
    ∀ (ρ : Teilbelegung (SV (n + 1) n)) (Z : Finset (SV (n + 1) n)),
      Widerlegt (schubfach (n + 1) n) T ρ → InvB k ρ Z →
      (t + 1) ^ (n - k) * t ^ Z.card ≤
        (t + 1) ^ (Z.card + (einsen ρ).card) * Baum.blaetter T := by
  induction T with
  | blatt _ =>
    intro ρ Z hW hI
    simp only [Widerlegt] at hW
    obtain ⟨hC, hv⟩ := hW
    simp only [Baum.blaetter, mul_one]
    simp only [schubfach, Set.mem_ofPred_eq] at hC
    rcases hC with ⟨i, rfl⟩ | ⟨i, i₂, j, hik, rfl⟩
    · have he := blatt_zeile hI (fun j => hv ⟨(i, j), true⟩ (by simp [taubenKlausel]))
      exact blatt_potential t _ _ n k (by omega)
    · exfalso
      exact hik (hI.basis.loch i i₂ j (hv ⟨(i, j), false⟩ (by simp [lochKlausel]))
        (hv ⟨(i₂, j), false⟩ (by simp [lochKlausel])))
  | knoten v _ _ iha ihb =>
    intro ρ Z hW hI
    obtain ⟨i, j⟩ := v
    rcases hv : ρ (i, j) with _ | c
    · simp only [Widerlegt, hv] at hW
      obtain ⟨hWa, hWb⟩ := hW
      have hZ : (i, j) ∉ Z := by
        intro h
        have h' := hI.basis.null_Z _ h
        rw [hv] at h'
        simp at h'
      have hM : (i, j) ∉ einsen ρ := by simp [einsen, hv]
      simp only [Baum.blaetter]
      by_cases hf : (∃ j', ρ (i, j') = some true) ∨ (∃ i', ρ (i', j) = some true)
      · -- Taube oder Loch schon vergeben: Der Delayer setzt 0.
        have h := iha _ Z hWa ⟨inv_erzwungen hI.basis hv hf, hI.zeile_klein⟩
        rw [einsen_setze_null hv] at h
        exact le_trans h (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      · by_cases hr : k ≤ (zeile Z i).card
        · -- Genug Prover-Nullen in Zeile i: Der Delayer setzt 1.
          have h := ihb _ (Z.filter (fun v => ¬ v.1 = i)) hWb
            ⟨inv_regel2 hI.basis hv hf, zeile_filter_le hI.zeile_klein i⟩
          rw [einsen_setze_eins, Finset.card_insert_eq_ite] at h
          simp only [hM, ↓reduceIte] at h
          have hkey := schluessel t (zeile Z i).card ht (le_trans hk hr)
          rw [← zeile_teilen Z i]
          exact fall_regel2 t _ _ _ _ _ _ hkey h
        · -- Sonst wählt der Prover; der Delayer erhält die Gewichte.
          have h0 := iha _ (insert (i, j) Z) hWa
            ⟨inv_frei_null hI.basis hv, zeile_einfuegen hI.zeile_klein (by omega)⟩
          have h1 := ihb _ Z hWb ⟨inv_frei_eins hI.basis hv hf, hI.zeile_klein⟩
          rw [einsen_setze_null hv, Finset.card_insert_eq_ite] at h0
          rw [einsen_setze_eins, Finset.card_insert_eq_ite] at h1
          simp only [hZ, hM, ↓reduceIte] at h0 h1
          exact fall_beide t _ _ _ _ _ h0 h1
    · cases c
      · simp only [Widerlegt, hv] at hW
        simp only [Baum.blaetter]
        exact le_trans (iha ρ Z hW hI) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
      · simp only [Widerlegt, hv] at hW
        simp only [Baum.blaetter]
        exact le_trans (ihb ρ Z hW hI) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

/-- **Asymmetrische Schranke:** Für t ≥ 1 und k ≥ t² hat jeder Entscheidungsbaum (also jede
    baumartige Resolutionswiderlegung), der PHP(n+1, n) widerlegt, mindestens (t+1)^(n−k)
    Blätter. -/
theorem schubfach_baum_asym (t k : ℕ) (ht : 1 ≤ t) (hk : t * t ≤ k) (T : Baum (SV (n + 1) n))
    (hT : Widerlegt (schubfach (n + 1) n) T leer) : (t + 1) ^ (n - k) ≤ Baum.blaetter T := by
  have h := schubfach_asym_kern t k ht hk T leer ∅ hT (invB_leer k)
  have he : einsen (leer : Teilbelegung (SV (n + 1) n)) = ∅ := by
    ext w
    simp [einsen, leer]
  rw [he, Finset.card_empty] at h
  calc (t + 1) ^ (n - k) = (t + 1) ^ (n - k) * t ^ 0 := by ring
    _ ≤ (t + 1) ^ (0 + 0) * Baum.blaetter T := h
    _ = Baum.blaetter T := by ring

/-- **2^Ω(n log n) für baumartige Resolution (Beyersdorff–Galesi–Lauria).** Mit n = 2t² Löchern
    hat jeder widerlegende Entscheidungsbaum für PHP(n+1, n) mindestens (t+1)^(t²) Blätter, also
    2^((n/2)·log₂(√(n/2)+1)). Die Schranke 2^n aus Teil E wird damit für große n deutlich
    übertroffen. -/
theorem schubfach_baum_nlogn (t : ℕ) (ht : 1 ≤ t)
    (T : Baum (SV (t * t + t * t + 1) (t * t + t * t)))
    (hT : Widerlegt (schubfach (t * t + t * t + 1) (t * t + t * t)) T leer) :
    (t + 1) ^ (t * t) ≤ Baum.blaetter T := by
  have h := schubfach_baum_asym t (t * t) ht le_rfl T hT
  rw [Nat.add_sub_cancel] at h
  exact h

/-- Dasselbe für baumartige Resolutionsbeweise. -/
theorem schubfach_baumresolution_nlogn (t : ℕ) (ht : 1 ≤ t)
    (R : RBaum (SV (t * t + t * t + 1) (t * t + t * t)))
    (hR : RBaum.korrekt (schubfach (t * t + t * t + 1) (t * t + t * t)) R)
    (hleer : RBaum.klausel R = ∅) : (t + 1) ^ (t * t) ≤ RBaum.blaetter R := by
  rw [← RBaum.blaetter_alsBaum]
  apply schubfach_baum_nlogn t ht
  apply RBaum.widerlegt_alsBaum _ R hR
  rw [hleer]
  intro l hl
  simp at hl

end SchubfachAsym

/-! ## Teil I – Allgemeine Resolution, Weite, Haken und Ben-Sasson–Wigderson

Allgemeine (DAG-artige) Resolution: Eine Klausel darf beliebig oft weiterverwendet werden. Ein
Beweis ist eine Liste; der Kopf ist die zuletzt abgeleitete Klausel. Bewiesen werden die
Korrektheit und die Unerfüllbarkeit bei einer Widerlegung. Die Sätze von Haken und von
Ben-Sasson–Wigderson stehen als genau formulierte Aussagen (`Prop`) da; sie sind hier NICHT
bewiesen. -/

/-- Die Klausel C ist aus F oder aus zwei früheren Zeilen durch Resolution über eine Variable
    (mit Abschwächung) gewonnen. -/
def ResSchritt (F : KNF V) (frueher : List (Klausel V)) (C : Klausel V) : Prop :=
  C ∈ F ∨ ∃ A ∈ frueher, ∃ B ∈ frueher, ∃ v : V,
    (∀ l ∈ A, l = ⟨v, true⟩ ∨ l ∈ C) ∧ (∀ l ∈ B, l = ⟨v, false⟩ ∨ l ∈ C)

/-- Die Liste ist eine Resolutionsableitung aus F. -/
def IstAbleitung (F : KNF V) : List (Klausel V) → Prop
  | [] => True
  | C :: rest => IstAbleitung F rest ∧ ResSchritt F rest C

/-- Eine Resolutionswiderlegung: eine Ableitung, die die leere Klausel enthält. Ihre Größe ist
    die Länge der Liste. -/
def ResWiderlegung (F : KNF V) (L : List (Klausel V)) : Prop :=
  IstAbleitung F L ∧ (∅ : Klausel V) ∈ L

/-- **Allgemeine Resolution ist korrekt.** -/
theorem ableitung_korrekt (F : KNF V) (σ : V → Bool) (hσ : knfErfuellt σ F) :
    ∀ L : List (Klausel V), IstAbleitung F L → ∀ C ∈ L, klauselErfuellt σ C := by
  intro L
  induction L with
  | nil =>
    intro _ C hC
    simp at hC
  | cons D rest ih =>
    intro hL C hC
    simp only [IstAbleitung] at hL
    obtain ⟨hrest, hD⟩ := hL
    rcases List.mem_cons.mp hC with rfl | hC
    · rcases hD with hF | ⟨A, hA, B, hB, v, hAC, hBC⟩
      · exact hσ _ hF
      · obtain ⟨la, hla, hwa⟩ := ih hrest A hA
        obtain ⟨lb, hlb, hwb⟩ := ih hrest B hB
        cases hv : σ v with
        | true =>
          rcases hBC lb hlb with h | h
          · subst h
            simp [hv] at hwb
          · exact ⟨lb, h, hwb⟩
        | false =>
          rcases hAC la hla with h | h
          · subst h
            simp [hv] at hwa
          · exact ⟨la, h, hwa⟩
    · exact ih hrest C hC

/-- Eine Resolutionswiderlegung zeigt die Unerfüllbarkeit. -/
theorem resWiderlegung_unerfuellbar (F : KNF V) (L : List (Klausel V))
    (hL : ResWiderlegung F L) : ¬ erfuellbar F := by
  rintro ⟨σ, hσ⟩
  exact leere_klausel σ (ableitung_korrekt F σ hσ L hL.1 ∅ hL.2)

/-- Die Weite einer Ableitung ist höchstens w: Jede Klausel ist endlich mit ≤ w Literalen. -/
def WeiteHoechstens (L : List (Klausel V)) (w : ℕ) : Prop :=
  ∀ C ∈ L, C.Finite ∧ C.ncard ≤ w

/-- Die Anfangsweite von F ist höchstens w₀. -/
def AnfangsweiteHoechstens (F : KNF V) (w₀ : ℕ) : Prop :=
  ∀ C ∈ F, C.Finite ∧ C.ncard ≤ w₀

/-- **Satz von Haken (1985), hier als Aussage, nicht bewiesen:** Jede allgemeine
    Resolutionswiderlegung von PHP(n+1, n) hat 2^Ω(n) Zeilen. -/
def HakenAussage : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, ∀ L : List (Klausel (SV (n + 1) n)),
    ResWiderlegung (schubfach (n + 1) n) L → 2 ^ (n / c) ≤ L.length

/-- **Größe-Weite-Satz von Ben-Sasson und Wigderson (2001), hier als Aussage, nicht bewiesen:**
    Hat F mit N Variablen und Anfangsweite w₀ eine Widerlegung mit S Zeilen, so hat F auch eine
    Widerlegung der Weite w mit (w − w₀)² ≤ C · N · (log₂ S + 1). Breite Widerlegungen
    erzwingen also lange. -/
def BSWAussage : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] (F : KNF V) (w₀ : ℕ) (L : List (Klausel V)),
    AnfangsweiteHoechstens F w₀ → ResWiderlegung F L →
      ∃ L' : List (Klausel V), ∃ w : ℕ, ResWiderlegung F L' ∧ WeiteHoechstens L' w ∧
        (w - w₀) ^ 2 ≤ C * Fintype.card V * (Nat.log 2 L.length + 1)

/-! ## Teil J – Clique-Färbungs-Formeln (Kandidat für Schnittebenen-Härte)

Die Formel sagt: Ein Graph auf N Knoten hat eine Clique der Größe k und ist mit c Farben
zulässig färbbar. Für c < k ist das unmöglich (bewiesen, mit demselben Schubfachargument wie in
Teil E). Pudlák (1997) hat mit Interpolation und einer Schranke für monotone reelle Schaltkreise
gezeigt, dass Schnittebenen für geeignete k, c exponentiell lange Widerlegungen brauchen; dieser
Satz ist hier NICHT formalisiert. -/

/-- Variablen: Kante {u, v}, „i-tes Cliquen-Mitglied ist u“, „u hat Farbe f“. -/
inductive CFVar (N k c : ℕ) where
  /-- u und v sind verbunden -/
  | kante : Fin N → Fin N → CFVar N k c
  /-- das i-te Cliquen-Mitglied ist u -/
  | mitglied : Fin k → Fin N → CFVar N k c
  /-- u hat Farbe f -/
  | farbe : Fin N → Fin c → CFVar N k c

/-- Die Clique-Färbungs-Formel CF(N, k, c). -/
def cliqueFaerbung (N k c : ℕ) : KNF (CFVar N k c) :=
  {C | (∃ i : Fin k, C = {l | ∃ u : Fin N, l = Literal.mk (CFVar.mitglied i u) true}) ∨
    (∃ (i i' : Fin k) (u : Fin N), i ≠ i' ∧
      C = {Literal.mk (CFVar.mitglied i u) false, Literal.mk (CFVar.mitglied i' u) false}) ∨
    (∃ (i i' : Fin k) (u v : Fin N), i ≠ i' ∧ u ≠ v ∧
      C = {Literal.mk (CFVar.mitglied i u) false, Literal.mk (CFVar.mitglied i' v) false,
        Literal.mk (CFVar.kante u v) true}) ∨
    (∃ u : Fin N, C = {l | ∃ f : Fin c, l = Literal.mk (CFVar.farbe u f) true}) ∨
    (∃ (u v : Fin N) (f : Fin c), u ≠ v ∧
      C = {Literal.mk (CFVar.farbe u f) false, Literal.mk (CFVar.farbe v f) false,
        Literal.mk (CFVar.kante u v) false})}

/-- **Eine k-Clique ist nicht mit c < k Farben färbbar:** CF(N, k, c) ist unerfüllbar. -/
theorem cliqueFaerbung_unerfuellbar {N k c : ℕ} (h : c < k) :
    ¬ erfuellbar (cliqueFaerbung N k c) := by
  rintro ⟨σ, hσ⟩
  have hM : ∀ i : Fin k, ∃ u : Fin N, σ (CFVar.mitglied i u) = true := by
    intro i
    have hmem : ({l | ∃ u : Fin N, l = Literal.mk (CFVar.mitglied i u) true} :
        Klausel (CFVar N k c)) ∈ cliqueFaerbung N k c := by
      simp only [cliqueFaerbung, Set.mem_ofPred_eq]
      exact Or.inl ⟨i, rfl⟩
    obtain ⟨l, hl, hw⟩ := hσ _ hmem
    simp only [Set.mem_ofPred_eq] at hl
    obtain ⟨u, rfl⟩ := hl
    exact ⟨u, hw⟩
  have hF : ∀ u : Fin N, ∃ f : Fin c, σ (CFVar.farbe u f) = true := by
    intro u
    have hmem : ({l | ∃ f : Fin c, l = Literal.mk (CFVar.farbe u f) true} :
        Klausel (CFVar N k c)) ∈ cliqueFaerbung N k c := by
      simp only [cliqueFaerbung, Set.mem_ofPred_eq]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, rfl⟩)))
    obtain ⟨l, hl, hw⟩ := hσ _ hmem
    simp only [Set.mem_ofPred_eq] at hl
    obtain ⟨f, rfl⟩ := hl
    exact ⟨f, hw⟩
  choose m hm using hM
  choose g hg using hF
  have hinj : Function.Injective (fun i => g (m i)) := by
    intro i i' hii
    have hgg : g (m i) = g (m i') := hii
    by_contra hne
    have hmu : m i ≠ m i' := by
      intro hme
      have hmem : ({Literal.mk (CFVar.mitglied i (m i)) false,
          Literal.mk (CFVar.mitglied i' (m i)) false} : Klausel (CFVar N k c)) ∈
          cliqueFaerbung N k c := by
        simp only [cliqueFaerbung, Set.mem_ofPred_eq]
        exact Or.inr (Or.inl ⟨i, i', m i, hne, rfl⟩)
      obtain ⟨l, hl, hw⟩ := hσ _ hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
      rcases hl with rfl | rfl
      · simp [hm i] at hw
      · rw [hme] at hw
        simp [hm i'] at hw
    have hkante : σ (CFVar.kante (m i) (m i')) = true := by
      have hmem : ({Literal.mk (CFVar.mitglied i (m i)) false,
          Literal.mk (CFVar.mitglied i' (m i')) false,
          Literal.mk (CFVar.kante (m i) (m i')) true} : Klausel (CFVar N k c)) ∈
          cliqueFaerbung N k c := by
        simp only [cliqueFaerbung, Set.mem_ofPred_eq]
        exact Or.inr (Or.inr (Or.inl ⟨i, i', m i, m i', hne, hmu, rfl⟩))
      obtain ⟨l, hl, hw⟩ := hσ _ hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
      rcases hl with rfl | rfl | rfl
      · simp [hm i] at hw
      · simp [hm i'] at hw
      · exact hw
    have hmem : ({Literal.mk (CFVar.farbe (m i) (g (m i))) false,
        Literal.mk (CFVar.farbe (m i') (g (m i))) false,
        Literal.mk (CFVar.kante (m i) (m i')) false} : Klausel (CFVar N k c)) ∈
        cliqueFaerbung N k c := by
      simp only [cliqueFaerbung, Set.mem_ofPred_eq]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m i, m i', g (m i), hmu, rfl⟩)))
    obtain ⟨l, hl, hw⟩ := hσ _ hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl | rfl
    · simp [hg (m i)] at hw
    · rw [hgg] at hw
      simp [hg (m i')] at hw
    · simp [hkante] at hw
  have hc := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hc
  omega

/-! ## Teil K – Größe und Weite in baumartiger Resolution (Ben-Sasson und Wigderson)

Satz (Ben-Sasson und Wigderson 2001, baumartige Form): Hat F (Anfangsweite ≤ w₀) eine
baumartige Widerlegung mit höchstens 2^d Blättern, so hat F eine Resolutionswiderlegung der
Weite ≤ w₀ + d. Umgekehrt: Braucht jede Widerlegung Weite > w, so hat jede baumartige
Widerlegung mehr als 2^(w − w₀) Blätter.

Beweisidee: Induktion über den Entscheidungsbaum mit der Restformel F|ρ. Am Knoten über v wird
der kleinere Teilbaum (≤ 2^(d−1) Blätter) mit Weite w₀ + d − 1 widerlegt und durch Hinzufügen
des Literals über v zu einer Ableitung der Einerklausel gehoben; mit ihr werden die Klauseln der
anderen Seite gewonnen, deren Widerlegung Weite w₀ + d hat. -/

/-- Ableitbarkeit mit Weite ≤ w: Jede benutzte Klausel ist endlich mit ≤ w Literalen. -/
inductive Ableitbar (F : KNF V) (w : ℕ) : Klausel V → Prop where
  /-- eine Klausel von F -/
  | ax {C : Klausel V} : C ∈ F → C.Finite → C.ncard ≤ w → Ableitbar F w C
  /-- Resolution über v (mit Abschwächung) -/
  | res {A B C : Klausel V} (v : V) : Ableitbar F w A → Ableitbar F w B →
      (∀ l ∈ A, l = ⟨v, true⟩ ∨ l ∈ C) → (∀ l ∈ B, l = ⟨v, false⟩ ∨ l ∈ C) →
      C.Finite → C.ncard ≤ w → Ableitbar F w C

/-- Ableitbare Klauseln sind wahr unter jeder erfüllenden Belegung. -/
theorem Ableitbar.korrekt {F : KNF V} {w : ℕ} {σ : V → Bool} (hσ : knfErfuellt σ F)
    {C : Klausel V} (h : Ableitbar F w C) : klauselErfuellt σ C := by
  induction h with
  | ax hC _ _ => exact hσ _ hC
  | res v _ _ hA hB _ _ ihA ihB =>
    obtain ⟨la, hla, hwa⟩ := ihA
    obtain ⟨lb, hlb, hwb⟩ := ihB
    cases hv : σ v with
    | true =>
      rcases hB lb hlb with e | e
      · subst e
        simp [hv] at hwb
      · exact ⟨lb, e, hwb⟩
    | false =>
      rcases hA la hla with e | e
      · subst e
        simp [hv] at hwa
      · exact ⟨la, e, hwa⟩

/-- Ist die leere Klausel ableitbar, ist F unerfüllbar. -/
theorem Ableitbar.unerfuellbar {F : KNF V} {w : ℕ} (h : Ableitbar F w ∅) : ¬ erfuellbar F := by
  rintro ⟨σ, hσ⟩
  exact leere_klausel σ (Ableitbar.korrekt hσ h)

theorem Ableitbar.mono {F : KNF V} {w w' : ℕ} {C : Klausel V} (h : Ableitbar F w C)
    (hw : w ≤ w') : Ableitbar F w' C := by
  induction h with
  | ax hC hfin hcw => exact .ax hC hfin (le_trans hcw hw)
  | res v _ _ hA hB hfin hcw ihA ihB => exact .res v ihA ihB hA hB hfin (le_trans hcw hw)

/-- Abschwächung: Aus A folgt jede endliche Oberklausel C der Weite ≤ w. -/
theorem Ableitbar.abschwaechen {F : KNF V} {w : ℕ} {A C : Klausel V} (h : Ableitbar F w A)
    (hAC : A ⊆ C) (hfin : C.Finite) (hcw : C.ncard ≤ w) (v : V) : Ableitbar F w C :=
  .res v h h (fun _ hl => Or.inr (hAC hl)) (fun _ hl => Or.inr (hAC hl)) hfin hcw

/-- Ersetzen: Sind alle Ausgangsklauseln von G (Weite ≤ W) aus F' ableitbar, so auch alles,
    was aus G ableitbar ist. -/
theorem Ableitbar.ersetzen {G F' : KNF V} {W : ℕ}
    (hG : ∀ C ∈ G, C.Finite → C.ncard ≤ W → Ableitbar F' W C) {D : Klausel V}
    (h : Ableitbar G W D) : Ableitbar F' W D := by
  induction h with
  | ax hC hfin hcw => exact hG _ hC hfin hcw
  | res v _ _ hA hB hfin hcw ihA ihB => exact .res v ihA ihB hA hB hfin hcw

/-- ρ erfüllt die Klausel E schon teilweise: Ein Literal ist belegt und wahr. -/
def erfuelltTeil (ρ : Teilbelegung V) (E : Klausel V) : Prop :=
  ∃ l ∈ E, ρ l.var = some l.pos

/-- Die Restklausel E|ρ: die Literale über noch freien Variablen. -/
def rest (ρ : Teilbelegung V) (E : Klausel V) : Klausel V :=
  {l | l ∈ E ∧ ρ l.var = none}

theorem mem_rest (ρ : Teilbelegung V) (E : Klausel V) (l : Literal V) :
    l ∈ rest ρ E ↔ l ∈ E ∧ ρ l.var = none := by
  simp only [rest, Set.mem_ofPred_eq]

theorem rest_teil (ρ : Teilbelegung V) (E : Klausel V) : rest ρ E ⊆ E :=
  fun l hl => ((mem_rest ρ E l).mp hl).1

/-- Die Restformel F|ρ: die von ρ nicht erfüllten Klauseln, ohne ihre falschen Literale. -/
def einschraenken (F : KNF V) (ρ : Teilbelegung V) : KNF V :=
  {D | ∃ E ∈ F, ¬ erfuelltTeil ρ E ∧ D = rest ρ E}

theorem mem_einschraenken (F : KNF V) (ρ : Teilbelegung V) (D : Klausel V) :
    D ∈ einschraenken F ρ ↔ ∃ E ∈ F, ¬ erfuelltTeil ρ E ∧ D = rest ρ E := by
  simp only [einschraenken, Set.mem_ofPred_eq]

theorem rest_leer (E : Klausel V) : rest leer E = E := by
  ext l
  rw [mem_rest]
  simp [leer]

theorem einschraenken_leer (F : KNF V) : einschraenken F leer = F := by
  ext D
  rw [mem_einschraenken]
  constructor
  · rintro ⟨E, hE, -, rfl⟩
    rwa [rest_leer]
  · intro hD
    refine ⟨D, hD, ?_, (rest_leer D).symm⟩
    rintro ⟨l, _, hs⟩
    simp [leer] at hs

theorem Baum.blaetter_pos (T : Baum V) : 1 ≤ Baum.blaetter T := by
  induction T with
  | blatt _ => simp [Baum.blaetter]
  | knoten _ _ _ iha _ =>
    simp only [Baum.blaetter]
    omega

theorem nicht_erfuellt_frueher [DecidableEq V] {ρ : Teilbelegung V} {v : V} (hv : ρ v = none)
    (b : Bool) {E : Klausel V} (h : ¬ erfuelltTeil (setze ρ v b) E) : ¬ erfuelltTeil ρ E := by
  rintro ⟨l, hl, hs⟩
  apply h
  have hlv : l.var ≠ v := by
    intro e
    rw [e, hv] at hs
    simp at hs
  exact ⟨l, hl, (setze_ungleich ρ b hlv).trans hs⟩

/-- Ist E unter ρ[v := b] nicht erfüllt, so liegt jedes freie Literal von E unter ρ entweder
    über v (dann ist es ⟨v, ¬b⟩) oder bleibt unter ρ[v := b] frei. -/
theorem rest_zerlegen [DecidableEq V] {ρ : Teilbelegung V} {v : V} {b : Bool} {E : Klausel V}
    (hns : ¬ erfuelltTeil (setze ρ v b) E) :
    ∀ l ∈ rest ρ E, l = ⟨v, !b⟩ ∨ l ∈ rest (setze ρ v b) E := by
  rintro ⟨y, p⟩ hl
  rw [mem_rest] at hl
  by_cases hy : y = v
  · left
    have hp : p = !b := by
      by_cases hpb : p = b
      · exfalso
        apply hns
        refine ⟨⟨y, p⟩, hl.1, ?_⟩
        rw [hy, hpb]
        exact setze_gleich ρ v b
      · cases p <;> cases b <;> first | rfl | exact absurd rfl hpb
    rw [hy, hp]
  · right
    exact (mem_rest _ _ _).mpr ⟨hl.1, (setze_ungleich ρ b hy).trans hl.2⟩

/-- **Heben:** Eine Ableitung aus F|ρ[v := b] wird durch Hinzufügen des Literals ⟨v, ¬b⟩ zu
    einer Ableitung aus F|ρ; die Weite wächst um höchstens 1. -/
theorem heben [DecidableEq V] {F : KNF V} {ρ : Teilbelegung V} {v : V} (hv : ρ v = none)
    (b : Bool) {w : ℕ} {C : Klausel V} (h : Ableitbar (einschraenken F (setze ρ v b)) w C) :
    Ableitbar (einschraenken F ρ) (w + 1) (insert ⟨v, !b⟩ C) := by
  induction h with
  | ax hC hfin hcw =>
    obtain ⟨E, hE, hns, rfl⟩ := (mem_einschraenken F _ _).mp hC
    have hD : rest ρ E ∈ einschraenken F ρ :=
      (mem_einschraenken F ρ _).mpr ⟨E, hE, nicht_erfuellt_frueher hv b hns, rfl⟩
    have hsub : rest ρ E ⊆ insert ⟨v, !b⟩ (rest (setze ρ v b) E) := by
      intro l hl
      rcases rest_zerlegen hns l hl with e | e
      · exact Set.mem_insert_iff.mpr (Or.inl e)
      · exact Set.mem_insert_of_mem _ e
    have hfin' := hfin.insert (⟨v, !b⟩ : Literal V)
    have hcard : (insert ⟨v, !b⟩ (rest (setze ρ v b) E)).ncard ≤ w + 1 :=
      le_trans (Set.ncard_insert_le _ _) (by omega)
    exact Ableitbar.abschwaechen
      (.ax hD (hfin'.subset hsub) (le_trans (Set.ncard_le_ncard hsub hfin') hcard))
      hsub hfin' hcard v
  | res u _ _ hA hB hfin hcw ihA ihB =>
    refine .res u ihA ihB ?_ ?_ (hfin.insert _) (le_trans (Set.ncard_insert_le _ _) (by omega))
    · intro l hl
      rcases Set.mem_insert_iff.mp hl with e | e
      · exact Or.inr (Set.mem_insert_iff.mpr (Or.inl e))
      · rcases hA l e with e' | e'
        · exact Or.inl e'
        · exact Or.inr (Set.mem_insert_of_mem _ e')
    · intro l hl
      rcases Set.mem_insert_iff.mp hl with e | e
      · exact Or.inr (Set.mem_insert_iff.mpr (Or.inl e))
      · rcases hB l e with e' | e'
        · exact Or.inl e'
        · exact Or.inr (Set.mem_insert_of_mem _ e')

/-- **Absenken:** Ist die Einerklausel ⟨v, ¬b⟩ aus F|ρ ableitbar, so wird jede Ableitung aus
    F|ρ[v := ¬b] (Weite W ≥ w₀) zu einer Ableitung aus F|ρ derselben Weite. -/
theorem absenken [DecidableEq V] {F : KNF V} {ρ : Teilbelegung V} {v : V} (hv : ρ v = none)
    (b : Bool) {w₀ W : ℕ} (hF : AnfangsweiteHoechstens F w₀) (hW : w₀ ≤ W)
    (hx : Ableitbar (einschraenken F ρ) W (insert ⟨v, !b⟩ ∅)) {D : Klausel V}
    (h : Ableitbar (einschraenken F (setze ρ v (!b))) W D) :
    Ableitbar (einschraenken F ρ) W D := by
  refine Ableitbar.ersetzen ?_ h
  intro D' hD' hfin hcw
  obtain ⟨E, hE, hns, rfl⟩ := (mem_einschraenken F _ _).mp hD'
  have hD : rest ρ E ∈ einschraenken F ρ :=
    (mem_einschraenken F ρ _).mpr ⟨E, hE, nicht_erfuellt_frueher hv (!b) hns, rfl⟩
  have hEfin := (hF E hE).1
  have hDw : Ableitbar (einschraenken F ρ) W (rest ρ E) :=
    .ax hD (hEfin.subset (rest_teil ρ E))
      (le_trans (Set.ncard_le_ncard (rest_teil ρ E) hEfin) (le_trans (hF E hE).2 hW))
  have hkey := rest_zerlegen hns
  cases b with
  | true =>
    refine .res v hDw hx (fun l hl => hkey l hl) ?_ hfin hcw
    intro l hl
    rcases Set.mem_insert_iff.mp hl with e | e
    · exact Or.inl e
    · simp at e
  | false =>
    refine .res v hx hDw ?_ (fun l hl => hkey l hl) hfin hcw
    intro l hl
    rcases Set.mem_insert_iff.mp hl with e | e
    · exact Or.inl e
    · simp at e

/-- **Kern des Satzes:** Widerlegt T die Formel F ab ρ mit höchstens 2^d Blättern, so ist die
    leere Klausel aus F|ρ mit Weite ≤ w₀ + d ableitbar. -/
theorem bsw_kern [DecidableEq V] (F : KNF V) (w₀ : ℕ) (hF : AnfangsweiteHoechstens F w₀)
    (T : Baum V) : ∀ (ρ : Teilbelegung V) (d : ℕ), Widerlegt F T ρ →
      Baum.blaetter T ≤ 2 ^ d → Ableitbar (einschraenken F ρ) (w₀ + d) ∅ := by
  induction T with
  | blatt C =>
    intro ρ d hW _
    simp only [Widerlegt] at hW
    obtain ⟨hC, hv⟩ := hW
    have hleer : (∅ : Klausel V) = rest ρ C := by
      ext l
      rw [mem_rest]
      constructor
      · intro h
        simp at h
      · rintro ⟨hl, hn⟩
        rw [hv l hl] at hn
        simp at hn
    have hmem : (∅ : Klausel V) ∈ einschraenken F ρ := by
      rw [mem_einschraenken]
      refine ⟨C, hC, ?_, hleer⟩
      rintro ⟨l, hl, hs⟩
      rw [hv l hl] at hs
      cases hp : l.pos <;> simp [hp] at hs
    exact .ax hmem Set.finite_empty (by simp)
  | knoten v a b iha ihb =>
    intro ρ d hW hd
    simp only [Baum.blaetter] at hd
    rcases hv : ρ v with _ | c
    · simp only [Widerlegt, hv] at hW
      obtain ⟨hWa, hWb⟩ := hW
      have ha1 := Baum.blaetter_pos a
      have hb1 := Baum.blaetter_pos b
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := by
        rcases d with _ | d'
        · rw [pow_zero] at hd
          exact absurd hd (by omega)
        · exact ⟨d', rfl⟩
      rw [pow_succ] at hd
      by_cases hab : Baum.blaetter a ≤ Baum.blaetter b
      · have h0 := iha (setze ρ v false) d' hWa (by omega)
        have h1 := ihb (setze ρ v true) (d' + 1) hWb (by rw [pow_succ]; omega)
        exact absenken hv false hF (by omega) ((heben hv false h0).mono (by omega)) h1
      · have h1 := ihb (setze ρ v true) d' hWb (by omega)
        have h0 := iha (setze ρ v false) (d' + 1) hWa (by rw [pow_succ]; omega)
        exact absenken hv true hF (by omega) ((heben hv true h1).mono (by omega)) h0
    · cases c
      · simp only [Widerlegt, hv] at hW
        exact iha ρ d hW (by omega)
      · simp only [Widerlegt, hv] at hW
        exact ihb ρ d hW (by omega)

/-- **Ben-Sasson–Wigderson, baumartig:** Eine baumartige Widerlegung (Entscheidungsbaum) mit
    höchstens 2^d Blättern liefert eine Resolutionswiderlegung der Weite ≤ w₀ + d. -/
theorem bsw_baumartig [DecidableEq V] (F : KNF V) (w₀ : ℕ) (hF : AnfangsweiteHoechstens F w₀)
    (T : Baum V) (hT : Widerlegt F T leer) (d : ℕ) (hd : Baum.blaetter T ≤ 2 ^ d) :
    Ableitbar F (w₀ + d) ∅ := by
  have h := bsw_kern F w₀ hF T leer d hT hd
  rwa [einschraenken_leer] at h

/-- **Größe ≥ 2^(Weite − Anfangsweite):** Gibt es keine Widerlegung der Weite w ≥ w₀, so hat
    jeder widerlegende Entscheidungsbaum mehr als 2^(w − w₀) Blätter. -/
theorem groesse_weite_baumartig [DecidableEq V] (F : KNF V) (w₀ w : ℕ)
    (hF : AnfangsweiteHoechstens F w₀) (hw : w₀ ≤ w) (hkein : ¬ Ableitbar F w ∅) (T : Baum V)
    (hT : Widerlegt F T leer) : 2 ^ (w - w₀) < Baum.blaetter T := by
  by_contra hlt
  apply hkein
  have h := bsw_baumartig F w₀ hF T hT (w - w₀) (not_lt.mp hlt)
  rwa [Nat.add_sub_of_le hw] at h

/-- Dasselbe für baumartige Resolutionsbeweise. -/
theorem groesse_weite_baumresolution (F : KNF V) (w₀ w : ℕ)
    (hF : AnfangsweiteHoechstens F w₀) (hw : w₀ ≤ w) (hkein : ¬ Ableitbar F w ∅)
    (R : RBaum V) (hR : RBaum.korrekt F R) (hleer : RBaum.klausel R = ∅) :
    2 ^ (w - w₀) < RBaum.blaetter R := by
  classical
  rw [← RBaum.blaetter_alsBaum]
  apply groesse_weite_baumartig F w₀ w hF hw hkein
  apply RBaum.widerlegt_alsBaum F R hR
  rw [hleer]
  intro l hl
  simp at hl

/-! ## Teil L – Schnittebenen (Cutting Planes) und ihre Korrektheit

Zeilen sind ganzzahlige Ungleichungen Σ_v a_v · x_v ≥ b über 0/1-Variablen. Regeln: Ausgangszeilen,
0 ≤ x_v ≤ 1, Addition, Multiplikation mit c ∈ ℕ und Division durch d > 0 mit Aufrunden der
rechten Seite auf c = ⌈b/d⌉, beschrieben durch d · (c − 1) < b ≤ d · c (Chvátal-Gomory-Schnitt),
wenn d alle Koeffizienten teilt. Eine Widerlegung leitet
0 ≥ b mit b > 0 ab. Bewiesen wird: Jede ableitbare Zeile gilt unter jeder 0/1-Belegung, die die
Ausgangszeilen erfüllt; übersetzt man eine KNF Klausel für Klausel in Zeilen, zeigt eine
Schnittebenen-Widerlegung ihre Unerfüllbarkeit. -/

/-- Eine Zeile: die ganzzahlige Ungleichung Σ_v koeff(v) · x_v ≥ schranke. -/
structure Ungleichung (V : Type*) where
  /-- die Koeffizienten -/
  koeff : V → ℤ
  /-- die rechte Seite -/
  schranke : ℤ

/-- Der Wert 0 oder 1 der Variablen v unter σ. -/
def wert (σ : V → Bool) (v : V) : ℤ :=
  if σ v = true then 1 else 0

theorem wert_null (σ : V → Bool) (v : V) : 0 ≤ wert σ v := by
  cases h : σ v <;> simp [wert, h]

theorem wert_eins (σ : V → Bool) (v : V) : wert σ v ≤ 1 := by
  cases h : σ v <;> simp [wert, h]

/-- Die linke Seite Σ_v koeff(v) · x_v unter σ. -/
def Ungleichung.links [Fintype V] (L : Ungleichung V) (σ : V → Bool) : ℤ :=
  ∑ v, L.koeff v * wert σ v

/-- σ erfüllt die Zeile. -/
def Ungleichung.gilt [Fintype V] (L : Ungleichung V) (σ : V → Bool) : Prop :=
  L.schranke ≤ L.links σ

/-- Summe zweier Zeilen. -/
def Ungleichung.plus (L₁ L₂ : Ungleichung V) : Ungleichung V :=
  ⟨fun v => L₁.koeff v + L₂.koeff v, L₁.schranke + L₂.schranke⟩

/-- Vielfaches einer Zeile mit c ∈ ℕ. -/
def Ungleichung.mal (L : Ungleichung V) (c : ℕ) : Ungleichung V :=
  ⟨fun v => (c : ℤ) * L.koeff v, (c : ℤ) * L.schranke⟩

/-- c ist die aufgerundete rechte Seite ⌈s/d⌉: d · (c − 1) < s ≤ d · c. -/
def IstAufgerundet (d : ℕ) (s c : ℤ) : Prop :=
  (d : ℤ) * (c - 1) < s ∧ s ≤ (d : ℤ) * c

/-- Division durch d; als rechte Seite wird c = ⌈b/d⌉ eingesetzt (siehe `IstAufgerundet`). -/
def Ungleichung.teile (L : Ungleichung V) (d : ℕ) (c : ℤ) : Ungleichung V :=
  ⟨fun v => L.koeff v / (d : ℤ), c⟩

/-- Die Zeile a · x_v ≥ b. -/
def Ungleichung.var [DecidableEq V] (v : V) (a b : ℤ) : Ungleichung V :=
  ⟨fun w => if w = v then a else 0, b⟩

/-- Ableitbarkeit im Schnittebenen-Kalkül aus den Zeilen A. -/
inductive SPAbleitbar [DecidableEq V] (A : Set (Ungleichung V)) : Ungleichung V → Prop where
  /-- eine Ausgangszeile -/
  | ax {L : Ungleichung V} : L ∈ A → SPAbleitbar A L
  /-- x_v ≥ 0 -/
  | null (v : V) : SPAbleitbar A (Ungleichung.var v 1 0)
  /-- −x_v ≥ −1 -/
  | eins (v : V) : SPAbleitbar A (Ungleichung.var v (-1) (-1))
  /-- Addition zweier Zeilen -/
  | plus {L₁ L₂ : Ungleichung V} :
      SPAbleitbar A L₁ → SPAbleitbar A L₂ → SPAbleitbar A (L₁.plus L₂)
  /-- Multiplikation mit c ∈ ℕ -/
  | mal {L : Ungleichung V} (c : ℕ) : SPAbleitbar A L → SPAbleitbar A (L.mal c)
  /-- Division durch d > 0, wenn d alle Koeffizienten teilt; die rechte Seite wird aufgerundet -/
  | teile {L : Ungleichung V} (d : ℕ) (c : ℤ) : 0 < d → (∀ v, (d : ℤ) ∣ L.koeff v) →
      IstAufgerundet d L.schranke c → SPAbleitbar A L → SPAbleitbar A (L.teile d c)

/-- Eine Schnittebenen-Widerlegung: eine ableitbare Zeile 0 ≥ b mit b > 0. -/
def SPWiderlegung [DecidableEq V] (A : Set (Ungleichung V)) : Prop :=
  ∃ L, SPAbleitbar A L ∧ (∀ v, L.koeff v = 0) ∧ 0 < L.schranke

theorem links_plus [Fintype V] (L₁ L₂ : Ungleichung V) (σ : V → Bool) :
    (L₁.plus L₂).links σ = L₁.links σ + L₂.links σ := by
  simp only [Ungleichung.links, Ungleichung.plus, add_mul, Finset.sum_add_distrib]

theorem links_mal [Fintype V] (L : Ungleichung V) (c : ℕ) (σ : V → Bool) :
    (L.mal c).links σ = (c : ℤ) * L.links σ := by
  simp only [Ungleichung.links, Ungleichung.mal, Finset.mul_sum, mul_assoc]

theorem links_teile [Fintype V] (L : Ungleichung V) (d : ℕ) (c : ℤ) (σ : V → Bool)
    (hdiv : ∀ v, (d : ℤ) ∣ L.koeff v) : L.links σ = (d : ℤ) * (L.teile d c).links σ := by
  simp only [Ungleichung.links, Ungleichung.teile, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← mul_assoc, Int.mul_ediv_cancel' (hdiv v)]

theorem links_var [Fintype V] [DecidableEq V] (v : V) (a b : ℤ) (σ : V → Bool) :
    (Ungleichung.var v a b).links σ = a * wert σ v := by
  simp only [Ungleichung.links, Ungleichung.var]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    simp [hw]
  · intro h
    exact absurd (Finset.mem_univ v) h

/-- Aufrunden: Ist s ≤ d · S mit ganzem S, d > 0 und d · (c − 1) < s, so ist c ≤ S. Hier
    geht ein, dass die linke Seite ganzzahlig ist. -/
theorem aufrunden (s S c d : ℤ) (hd : 0 < d) (hc : d * (c - 1) < s) (h : s ≤ d * S) :
    c ≤ S := by
  by_contra hlt
  have h1 : S ≤ c - 1 := by omega
  have h2 : d * S ≤ d * (c - 1) := mul_le_mul_of_nonneg_left h1 hd.le
  linarith

/-- Die aufgerundete rechte Seite ist eindeutig bestimmt. -/
theorem aufgerundet_eindeutig {d : ℕ} {s c c' : ℤ} (hd : 0 < d) (h : IstAufgerundet d s c)
    (h' : IstAufgerundet d s c') : c = c' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have a1 : c ≤ c' := aufrunden s c' c d hd' h1 h2'
  have a2 : c' ≤ c := aufrunden s c c' d hd' h1' h2
  omega

theorem gilt_null [Fintype V] [DecidableEq V] (σ : V → Bool) (v : V) :
    (Ungleichung.var v 1 0).gilt σ := by
  unfold Ungleichung.gilt
  rw [links_var]
  change (0 : ℤ) ≤ 1 * wert σ v
  linarith [wert_null σ v]

theorem gilt_eins [Fintype V] [DecidableEq V] (σ : V → Bool) (v : V) :
    (Ungleichung.var v (-1) (-1)).gilt σ := by
  unfold Ungleichung.gilt
  rw [links_var]
  change (-1 : ℤ) ≤ -1 * wert σ v
  linarith [wert_eins σ v]

theorem gilt_plus [Fintype V] {L₁ L₂ : Ungleichung V} {σ : V → Bool} (h₁ : L₁.gilt σ)
    (h₂ : L₂.gilt σ) : (L₁.plus L₂).gilt σ := by
  unfold Ungleichung.gilt at h₁ h₂ ⊢
  rw [links_plus]
  change L₁.schranke + L₂.schranke ≤ L₁.links σ + L₂.links σ
  linarith

theorem gilt_mal [Fintype V] {L : Ungleichung V} {σ : V → Bool} (c : ℕ) (h : L.gilt σ) :
    (L.mal c).gilt σ := by
  unfold Ungleichung.gilt at h ⊢
  rw [links_mal]
  change (c : ℤ) * L.schranke ≤ (c : ℤ) * L.links σ
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem gilt_teile [Fintype V] {L : Ungleichung V} {σ : V → Bool} (d : ℕ) (c : ℤ)
    (hd : 0 < d) (hdiv : ∀ v, (d : ℤ) ∣ L.koeff v) (hc : (d : ℤ) * (c - 1) < L.schranke)
    (h : L.gilt σ) : (L.teile d c).gilt σ := by
  unfold Ungleichung.gilt at h ⊢
  rw [links_teile L d c σ hdiv] at h
  change c ≤ (L.teile d c).links σ
  exact aufrunden _ _ _ _ (by exact_mod_cast hd) hc h

/-- **Schnittebenen sind korrekt:** Jede ableitbare Zeile gilt unter jeder 0/1-Belegung, die
    alle Ausgangszeilen erfüllt. -/
theorem SPAbleitbar.korrekt [Fintype V] [DecidableEq V] {A : Set (Ungleichung V)}
    {σ : V → Bool} (hA : ∀ L ∈ A, L.gilt σ) {L : Ungleichung V} (h : SPAbleitbar A L) :
    L.gilt σ := by
  induction h with
  | ax hL => exact hA _ hL
  | null v => exact gilt_null σ v
  | eins v => exact gilt_eins σ v
  | plus _ _ ih₁ ih₂ => exact gilt_plus ih₁ ih₂
  | mal c _ ih => exact gilt_mal c ih
  | teile d c hd hdiv hc _ ih => exact gilt_teile d c hd hdiv hc.1 ih

/-- Eine Schnittebenen-Widerlegung schließt jede 0/1-Lösung der Ausgangszeilen aus. -/
theorem SPWiderlegung.korrekt [Fintype V] [DecidableEq V] {A : Set (Ungleichung V)}
    (h : SPWiderlegung A) (σ : V → Bool) (hA : ∀ L ∈ A, L.gilt σ) : False := by
  obtain ⟨L, hL, h0, hpos⟩ := h
  have hg := SPAbleitbar.korrekt hA hL
  unfold Ungleichung.gilt Ungleichung.links at hg
  simp only [h0, zero_mul, Finset.sum_const_zero] at hg
  omega

theorem treffer_nonneg (σ : V → Bool) (v : V) (P Q : Prop) [Decidable P] [Decidable Q] :
    0 ≤ (if P then wert σ v else 0) + (if Q then 1 - wert σ v else 0) := by
  have h0 := wert_null σ v
  have h1 := wert_eins σ v
  split_ifs <;> linarith

theorem treffer_pos (σ : V → Bool) (v : V) (P Q : Prop) [Decidable P] [Decidable Q]
    (h : (P ∧ σ v = true) ∨ (Q ∧ σ v = false)) :
    1 ≤ (if P then wert σ v else 0) + (if Q then 1 - wert σ v else 0) := by
  rcases h with ⟨hP, hv⟩ | ⟨hQ, hv⟩
  · have hw : wert σ v = 1 := by simp [wert, hv]
    split_ifs <;> linarith
  · have hw : wert σ v = 0 := by simp [wert, hv]
    split_ifs <;> linarith

open scoped Classical in
/-- Die Klausel C als Zeile: Σ_{x_v ∈ C} x_v − Σ_{¬x_v ∈ C} x_v ≥ 1 − #{v : ¬x_v ∈ C}, d. h.
    Σ_{x_v ∈ C} x_v + Σ_{¬x_v ∈ C} (1 − x_v) ≥ 1. -/
noncomputable def klauselZeile [Fintype V] (C : Klausel V) : Ungleichung V :=
  ⟨fun v => (if Literal.mk v true ∈ C then 1 else 0) - (if Literal.mk v false ∈ C then 1 else 0),
    1 - ∑ v, (if Literal.mk v false ∈ C then 1 else 0)⟩

/-- Eine erfüllte Klausel ergibt eine erfüllte Zeile. -/
theorem klausel_gilt [Fintype V] {σ : V → Bool} {C : Klausel V} (hC : klauselErfuellt σ C) :
    (klauselZeile C).gilt σ := by
  classical
  obtain ⟨⟨x, p⟩, hl, hw⟩ := hC
  have hsum : (klauselZeile C).links σ + ∑ v, (if Literal.mk v false ∈ C then (1 : ℤ) else 0) =
      ∑ v, ((if Literal.mk v true ∈ C then wert σ v else 0) +
        (if Literal.mk v false ∈ C then 1 - wert σ v else 0)) := by
    simp only [Ungleichung.links, klauselZeile]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs <;> ring
  have hpos := treffer_pos σ x (Literal.mk x true ∈ C) (Literal.mk x false ∈ C)
    (by
      cases p with
      | true => exact Or.inl ⟨hl, hw⟩
      | false => exact Or.inr ⟨hl, hw⟩)
  have hle : (if Literal.mk x true ∈ C then wert σ x else 0) +
      (if Literal.mk x false ∈ C then 1 - wert σ x else 0) ≤
      ∑ v, ((if Literal.mk v true ∈ C then wert σ v else 0) +
        (if Literal.mk v false ∈ C then 1 - wert σ v else 0)) :=
    Finset.single_le_sum (f := fun v => (if Literal.mk v true ∈ C then wert σ v else 0) +
        (if Literal.mk v false ∈ C then 1 - wert σ v else 0))
      (fun v _ => treffer_nonneg σ v _ _) (Finset.mem_univ x)
  unfold Ungleichung.gilt
  change 1 - ∑ v, (if Literal.mk v false ∈ C then (1 : ℤ) else 0) ≤ (klauselZeile C).links σ
  linarith

/-- Die Formel F als Menge von Zeilen. -/
noncomputable def knfZeilen [Fintype V] (F : KNF V) : Set (Ungleichung V) :=
  klauselZeile '' F

/-- **Schnittebenen sind ein korrektes Beweissystem für UNSAT:** Eine Schnittebenen-Widerlegung
    der übersetzten Formel zeigt, dass F unerfüllbar ist. -/
theorem schnittebenen_korrekt [Fintype V] [DecidableEq V] (F : KNF V)
    (h : SPWiderlegung (knfZeilen F)) : ¬ erfuellbar F := by
  rintro ⟨σ, hσ⟩
  refine SPWiderlegung.korrekt h σ ?_
  rintro L ⟨C, hC, rfl⟩
  exact klausel_gilt (hσ C hC)

end SATBeweiskomplexitaet
