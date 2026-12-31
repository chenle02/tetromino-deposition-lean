/-
Le Chen. What the shell tests read, in sticky units. A shell reads the
launches between its two physical times only. Book, Chapter 19. After `Exchange/Radii/Crops`
and `Exchange/Radii/Guard`.
-/
module

public import TetrominoDeposition.Mix.Realize.Units
public import TetrominoDeposition.Mix.ShellTestsTarget
public import TetrominoDeposition.Exchange.Radii.Guard

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Realize

open Ages (Diagram)
open Exchange Exchange.Radii
open Exchange.Match (hole)
open Shells Shells.Fresh
open Shells.Variables (Band side span inner outer radius)
open Cell (RecordZ Copies Horizon Tag splice)

/-- The increments of half a record after the time a, for the duration s. -/
def cropAt (a s : ℝ≥0) (x : RecordZ) : RecordZ := fun p t => x p (a + min t s) - x p a

lemma cropAt_off {a s : ℝ≥0} {b : Horizon} {x y : RecordZ} (h : splice b x 0 = splice b y 0)
    (hb : ∀ p, b p ≤ a) : cropAt a s x = cropAt a s y := by
  have key (p : Tag) (t : ℝ≥0) (ht : b p ≤ t) : x p t - x p (b p) = y p t - y p (b p) := by
    simpa [splice, min_eq_right ht] using congrFun (congrFun h p) t
  funext p t
  have h1 := key p (a + min t s) ((hb p).trans le_self_add)
  have h2 := key p a (hb p)
  unfold cropAt
  linarith

/-- The increments read the launches in (a, a+s] only. -/
lemma cropAt_same {a s : ℝ≥0} {x y : RecordZ} (hx : Half x) (hy : Half y)
    (h : ∀ p t, a < t → t ≤ a + s → (Jump x p t ↔ Jump y p t)) : cropAt a s x = cropAt a s y := by
  let c : Horizon := fun _ => a + s
  let b : Horizon := fun _ => a
  have cut (z : RecordZ) : cropAt a s (splice c 0 z) = cropAt a s z := by
    funext p t
    have h1 : a + min t s ≤ a + s := add_le_add_right (min_le_right _ _) _
    have h2 : a ≤ a + s := le_self_add
    simp only [cropAt, splice, c, min_eq_left h1, min_eq_left h2, Pi.zero_apply]; ring
  have e : splice b (splice c 0 x) 0 = splice b (splice c 0 y) 0 := by
    refine (off_iff b (in_half c hx) (in_half c hy)).2 fun p t ht => ?_
    rw [in_jump c hx, in_jump c hy]
    exact and_congr_right fun h2 => h p t ht h2
  rw [← cut x, ← cut y]
  exact cropAt_off e fun _ => le_rfl

section OneDiagram

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

lemma physical_le {s t : ℝ} (h : s ≤ t) : X.physical s ≤ X.physical t :=
  Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right h X.pos.le)

lemma physical_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    X.physical s + X.physical t = X.physical (s + t) := by
  unfold Diagram.physical
  rw [add_div, Real.toNNReal_add (div_nonneg hs X.pos.le) (div_nonneg ht X.pos.le)]

lemma physical_coe {s : ℝ} (hs : 0 ≤ s) : (X.physical s : ℝ) = s / X.α :=
  Real.coe_toNNReal _ (div_nonneg hs X.pos.le)

lemma span_pos (I : Band) : 0 < span I := by
  unfold span Shells.Variables.radius; positivity

lemma inner_nonneg (I : Band) : 0 ≤ inner I := by
  unfold Shells.Variables.inner; split_ifs
  exacts [le_rfl, (span_pos I).le]

lemma ageCrop_eq (I : Band) (x : RecordZ) :
    ageCrop X I x = cropAt (X.physical (inner I)) (X.physical (span I)) x := rfl

variable {U : Band → ℕ → RecordZ × RecordZ → ℝ} {κ Z : ℝ}

lemma test_read {I : Band} {j : ℕ} {z z' : Copies} (h : ageRead X I z = ageRead X I z') :
    z ∈ shellTest X U κ Z I j ↔ z' ∈ shellTest X U κ Z I j := by
  simp only [shellTest, mem_ofPred_eq, h]

/-- A shell test reads the launches of its own shell only. -/
theorem test_same {I : Band} {j : ℕ} {z z' : Copies} (hz : ∀ k, RegularAxis (side k z))
    (hz' : ∀ k, RegularAxis (side k z'))
    (hs : ∀ k t p, inner I / X.α < |t| → |t| ≤ outer I / X.α →
      (Launch (side k z) t p ↔ Launch (side k z') t p)) :
    z ∈ shellTest X U κ Z I j ↔ z' ∈ shellTest X U κ Z I j := by
  have key (k : Bool) : ageCrop X I (side I.1 (side k z)) = ageCrop X I (side I.1 (side k z')) := by
    rw [ageCrop_eq, ageCrop_eq]
    refine cropAt_same (half_side (hz k) _) (half_side (hz' k) _) fun p t h1 h2 => ?_
    have ht : 0 < t := lt_of_le_of_lt zero_le h1
    have h1' : inner I / X.α < t := by
      rw [← physical_coe (X := X) (inner_nonneg I)]; exact_mod_cast h1
    have h2' : (t:ℝ) ≤ outer I / X.α := by
      rw [physical_add (inner_nonneg I) (span_pos I).le] at h2
      change (t:ℝ) ≤ (Shells.Variables.inner I + span I) / X.α
      rw [← physical_coe (X := X) (add_nonneg (inner_nonneg I) (span_pos I).le)]
      exact_mod_cast h2
    have ht' : (0:ℝ) < t := ht
    rw [half_launch (hz k) _ p ht, half_launch (hz' k) _ p ht]
    refine hs k _ p ?_ ?_ <;> split_ifs <;> simpa [abs_of_pos ht'] using ‹_›
  exact test_read (Prod.ext (key true) (key false))

/-! ### The inner tests, the outer tests and the strips -/

variable (X U κ Z) in
/-- The tests at the radius 2^j on the shells inside [-h 2^j, h 2^j]. -/
def ageInside (h : ℝ) (j : ℕ) : Set Copies :=
  {z | ∀ I, outer I ≤ h * radius j → z ∈ shellTest X U κ Z I j}

variable (X U κ Z) in
/-- The tests at the radius 2^j on the other shells. -/
def ageOutside (h : ℝ) (j : ℕ) : Set Copies :=
  {z | ∀ I, h * radius j < outer I → z ∈ shellTest X U κ Z I j}

variable (X U κ Z) in
/-- The tests at the radii 2^j, j in J, on the four strips of the radius 2^l. -/
def ageStrips (l : ℕ) (J : Set ℕ) : Set Copies :=
  {z | ∀ j ∈ J, ∀ I : Band, I.2 = l ∨ I.2 = l+1 → z ∈ shellTest X U κ Z I j}

lemma good_split (h : ℝ) (j : ℕ) :
    shellsGood X U κ Z j = ageInside X U κ Z h j ∩ ageOutside X U κ Z h j := by
  ext z
  exact ⟨fun g => ⟨fun I _ => g I, fun I _ => g I⟩,
    fun g I => (le_or_gt (outer I) (h * radius j)).elim (g.1 I) (g.2 I)⟩

/-- The inner tests read only the launches at |t| ≤ h 2^j / α. -/
theorem inside_same {h : ℝ} {j : ℕ} {z z' : Copies} (hz : ∀ k, RegularAxis (side k z))
    (hz' : ∀ k, RegularAxis (side k z'))
    (hs : ∀ k t p, |t| ≤ h * ageRadius X j →
      (Launch (side k z) t p ↔ Launch (side k z') t p)) :
    z ∈ ageInside X U κ Z h j ↔ z' ∈ ageInside X U κ Z h j := by
  refine forall_congr' fun I => imp_congr_right fun hI => test_same hz hz' fun k t p _ h2 =>
    hs k t p (h2.trans ?_)
  rw [ageRadius, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hI X.pos.le

/-- The outer tests read only the launches off the hole of radius h 2^j, for a dyadic h 2^j. -/
theorem outside_same {A : ℝ → ℝ} {D h : ℝ} {j e : ℕ} {z z' : Copies}
    (he : h * radius j = radius e)
    (hs : SameOutside (hole (ageScales X A) (ageRadius X j) D h) z z') :
    z ∈ ageOutside X U κ Z h j ↔ z' ∈ ageOutside X U κ Z h j := by
  refine forall_congr' fun I => imp_congr_right fun hI => ?_
  have hb (p : Tag) : hole (ageScales X A) (ageRadius X j) D h p ≤ X.physical (inner I) := by
    unfold hole
    split_ifs
    · rw [ageRadius, ← mul_div_assoc]
      rw [he] at hI ⊢
      exact physical_le (inner_of_outer hI)
    · exact zero_le
  have key (k : Bool) : ageCrop X I (side I.1 (side k z)) = ageCrop X I (side I.1 (side k z')) := by
    rw [ageCrop_eq, ageCrop_eq]
    refine cropAt_off ?_ hb
    have h1 := congrArg Prod.fst hs
    have h2 := congrArg Prod.snd hs
    cases k <;> cases I.1
    · exact congrArg Prod.snd h2
    · exact congrArg Prod.fst h2
    · exact congrArg Prod.snd h1
    · exact congrArg Prod.fst h1
  exact test_read (Prod.ext (key true) (key false))

/-- The strips read only the launches at the times between r/2 and 2r, for r = 2^l/α. -/
theorem strips_reads {l : ℕ} {J : Set ℕ} (hl : 1 ≤ l) {z z' : Copies}
    (hz : ∀ k, RegularAxis (side k z)) (hz' : ∀ k, RegularAxis (side k z'))
    (hs : ∀ k t p, ageRadius X l / 2 < |t| → |t| ≤ 2 * ageRadius X l →
      (Launch (side k z) t p ↔ Launch (side k z') t p)) :
    z ∈ ageStrips X U κ Z l J ↔ z' ∈ ageStrips X U κ Z l J := by
  refine forall_congr' fun j => imp_congr_right fun _ => forall_congr' fun I =>
    imp_congr_right fun hI => test_same hz hz' fun k t p h1 h2 => ?_
  obtain ⟨f1, f2⟩ := (strip_faces hl I).1 hI
  have g1 := div_le_div_of_nonneg_right f1 X.pos.le
  have g2 := div_le_div_of_nonneg_right f2 X.pos.le
  refine hs k t p (lt_of_le_of_lt ?_ h1) (h2.trans ?_)
  · rw [ageRadius, div_right_comm]; exact g1
  · rw [ageRadius, ← mul_div_assoc]; exact g2

/-- Launches changed on the strips of 2^l alone keep the inner tests of a larger radius, if the
strips pass before and after. -/
theorem inside_kept {l : ℕ} {J : Set ℕ} (hl : 1 ≤ l) {h : ℝ} {j : ℕ} (hj : j ∈ J)
    {z z' : Copies} (hz : ∀ k, RegularAxis (side k z)) (hz' : ∀ k, RegularAxis (side k z'))
    (hs : ∀ k t p, ¬(ageRadius X l / 2 < |t| ∧ |t| < 2 * ageRadius X l) →
      (Launch (side k z) t p ↔ Launch (side k z') t p))
    (g : z ∈ ageStrips X U κ Z l J) (g' : z' ∈ ageStrips X U κ Z l J) :
    z ∈ ageInside X U κ Z h j ↔ z' ∈ ageInside X U κ Z h j := by
  refine forall_congr' fun I => imp_congr_right fun _ => ?_
  by_cases hI : I.2 = l ∨ I.2 = l+1
  · exact ⟨fun _ => g' j hj I hI, fun _ => g j hj I hI⟩
  · refine test_same hz hz' fun k t p h1 h2 => hs k t p fun h => ?_
    rcases (strip_faces hl I).2 hI with h3 | h3
    · have := div_le_div_of_nonneg_right h3 X.pos.le
      rw [div_right_comm] at this
      exact absurd h.1 (not_lt.2 (h2.trans this))
    · have := div_le_div_of_nonneg_right h3 X.pos.le
      rw [mul_div_assoc] at this
      exact absurd h.2 (not_lt.2 (this.trans h1.le))

/-! ### Measurability and exchanges -/

variable {A : ℝ → ℝ} {t₀ D F : ℝ}

lemma test_meas (hU : ShellReaders X A t₀ D F U) (I : Band) (j : ℕ) :
    MeasurableSet (shellTest X U κ Z I j) :=
  measurableSet_le ((hU.measurable I j).comp (hU.read I)) measurable_const

lemma inside_meas (hU : ShellReaders X A t₀ D F U) (h : ℝ) (j : ℕ) :
    MeasurableSet (ageInside X U κ Z h j) := by
  simp only [ageInside, ofPred_forall]
  exact MeasurableSet.iInter fun I => MeasurableSet.iInter fun _ => test_meas hU I j

lemma outside_meas (hU : ShellReaders X A t₀ D F U) (h : ℝ) (j : ℕ) :
    MeasurableSet (ageOutside X U κ Z h j) := by
  simp only [ageOutside, ofPred_forall]
  exact MeasurableSet.iInter fun I => MeasurableSet.iInter fun _ => test_meas hU I j

lemma strips_meas (hU : ShellReaders X A t₀ D F U) (l : ℕ) (J : Set ℕ) :
    MeasurableSet (ageStrips X U κ Z l J) := by
  simp only [ageStrips, ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun I =>
    MeasurableSet.iInter fun _ => test_meas hU I j

/-- No test at a radius sees the exchange at this or a smaller one. -/
lemma test_exchange (hU : ShellReaders X A t₀ D F U) (I : Band) {l j : ℕ} (hl : l ≤ j)
    (z : Copies) : Cell.exchangeAt (ageCylinder X A t₀ D l) z ∈ shellTest X U κ Z I j ↔
      z ∈ shellTest X U κ Z I j := by
  simp only [shellTest, mem_ofPred_eq, hU.invariant I j l hl z]

end OneDiagram

end TetrominoDeposition.Mix.Realize
