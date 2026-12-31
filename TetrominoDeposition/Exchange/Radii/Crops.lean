/-
Le Chen. What the shell tests read. The tests on the shells inside [-hr,hr] read the
launches at |t| ≤ hr only; the other ones read the launches off the hole I_r only. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Off
public import TetrominoDeposition.Exchange.Radii.Shell
import TetrominoDeposition.Exchange.OperationsLaws

@[expose] public section
noncomputable section

open Set Function
open scoped NNReal

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Fresh Shells.Variables
open Cell (AxisZ RecordZ Copies Horizon Tag splice refill)
open Match (hole)

variable {x y : RecordZ} {b : Horizon} {I : Band}

lemma in_mix (b : Horizon) {x : RecordZ} (hx : Half x) : splice b 0 x = mix 0 b 0 x := by
  funext p t
  rw [mix_apply (a := 0) (fun _ => zero_le)]
  simp [splice, (hx.paths p).1]

lemma in_half (b : Horizon) {x : RecordZ} (hx : Half x) : Half (splice b 0 x) := by
  rw [in_mix b hx]
  exact (simple_zero.mix (fun _ => zero_le) (simple_of_half hx)
    fun p _ t h _ => not_jump_zero p t h).half

lemma in_jump (b : Horizon) {x : RecordZ} (hx : Half x) (p : Tag) (t : ℝ≥0) :
    Jump (splice b 0 x) p t ↔ t ≤ b p ∧ Jump x p t := by
  rw [in_mix b hx, mix_jump (A := 0) (fun _ => zero_le) simple_zero (simple_of_half hx)]
  by_cases h : (0 : Horizon) p < t ∧ t ≤ b p
  · rw [ite_eq_left h]
    exact ⟨fun g => ⟨h.2, g⟩, And.right⟩
  · rw [ite_eq_right h]
    exact ⟨fun g => absurd g (not_jump_zero p t), fun g => absurd ⟨g.2.1, g.1⟩ h⟩

/-- Two halves with the same launches up to a are equal up to a. -/
lemma equal_to (hx : Half x) (hy : Half y) {a : ℝ≥0}
    (h : ∀ p t, t ≤ a → (Jump x p t ↔ Jump y p t)) (p : Tag) {t : ℝ≥0} (ht : t ≤ a) :
    x p t = y p t := by
  let c : Horizon := fun _ => a
  have e : splice c 0 x = splice c 0 y := by
    refine Match.half_ext (in_half c hx) (in_half c hy) fun p t => ?_
    rw [in_jump c hx, in_jump c hy]
    exact and_congr_right fun ht => h p t ht
  have := congrFun (congrFun e p) t
  simpa [splice, c, min_eq_left ht] using this

lemma crop_in {a : ℝ} (h : ∀ p t, t ≤ a.toNNReal → x p t = y p t) (hI : outer I ≤ a) :
    crop I x = crop I y := by
  have h1 : (0:ℝ) ≤ Variables.inner I := by
    unfold Variables.inner span Variables.radius; split_ifs <;> positivity
  have h2 : (0:ℝ) ≤ span I := by unfold span Variables.radius; positivity
  have h3 : (Variables.inner I).toNNReal + (span I).toNNReal ≤ a.toNNReal := by
    rw [← Real.toNNReal_add h1 h2]
    exact Real.toNNReal_le_toNNReal hI
  funext p t
  unfold crop
  rw [h p _ ((add_le_add_right (min_le_right _ _) _).trans h3), h p _ (le_self_add.trans h3)]

lemma crop_off (h : splice b x 0 = splice b y 0) (hb : ∀ p, b p ≤ (Variables.inner I).toNNReal) :
    crop I x = crop I y := by
  have key (p : Tag) (t : ℝ≥0) (ht : b p ≤ t) : x p t - x p (b p) = y p t - y p (b p) := by
    simpa [splice, min_eq_right ht] using congrFun (congrFun h p) t
  funext p t
  have h1 := key p ((Variables.inner I).toNNReal + min t (span I).toNNReal) ((hb p).trans le_self_add)
  have h2 := key p (Variables.inner I).toNNReal (hb p)
  unfold crop
  linarith

/-- The launches of one half. -/
lemma half_launch {X : AxisZ} (hX : RegularAxis X) (e : Bool) (p : Tag) {t : ℝ≥0} (ht : 0 < t) :
    Jump (side e X) p t ↔ Launch X (if e then (t:ℝ) else -t) p := by
  have h : (0:ℝ) < t := ht
  cases e
  · rw [ite_eq_right (by simp), Ops.launch_jump hX, ite_eq_right (by linarith)]
    simp [side]
  · rw [ite_eq_left rfl, Ops.launch_jump hX, ite_eq_left h]
    simp [side]

/-- The tests on the shells inside [-a,a] read only the launches at |t| ≤ a. -/
theorem inside_same {U : Readers} {ρ Z D h : ℝ} {j : ℕ} {z z' : Copies}
    (hz : ∀ k, RegularAxis (side k z)) (hz' : ∀ k, RegularAxis (side k z'))
    (hs : ∀ k t p, |t| ≤ h * Variables.radius j →
      (Launch (side k z) t p ↔ Launch (side k z') t p)) :
    z ∈ inside U ρ Z D h j ↔ z' ∈ inside U ρ Z D h j := by
  refine forall_congr' fun I => imp_congr_right fun hI => ?_
  have key (k : Bool) : crop I (side I.1 (side k z)) = crop I (side I.1 (side k z')) := by
    refine crop_in (a := h * Variables.radius j) (fun p t ht => ?_) hI
    have half {X : AxisZ} (hX : RegularAxis X) (e : Bool) : Half (side e X) := by
      cases e
      · exact (regular_iff.mp hX).2
      · exact (regular_iff.mp hX).1
    refine equal_to (half (hz k) _) (half (hz' k) _) (fun p t ht => ?_) p ht
    by_cases h0 : 0 < t
    · rw [half_launch (hz k) _ p h0, half_launch (hz' k) _ p h0]
      refine hs k _ p ?_
      have h1 : (0:ℝ) < t := h0
      have h2 : (t:ℝ) ≤ h * Variables.radius j := (Real.le_toNNReal_iff_coe_le' h0).1 ht
      split_ifs
      · rwa [abs_of_pos h1]
      · rwa [abs_neg, abs_of_pos h1]
    · exact ⟨fun g => absurd g.1 h0, fun g => absurd g.1 h0⟩
  have e : readBand I z = readBand I z' := Prod.ext (key true) (key false)
  simp only [test, Variables.value, mem_ofPred_eq, e]

/-- A shell that is not inside a dyadic [-a,a] starts at a or later. -/
lemma inner_of_outer {e : ℕ} (h : Variables.radius e < outer I) :
    Variables.radius e ≤ Variables.inner I := by
  obtain ⟨i, k⟩ := I
  unfold outer Variables.inner span Variables.level Variables.radius at *
  cases k with
  | zero =>
    have : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
    norm_num at h
    linarith
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] at h ⊢
    have h1 : (2:ℝ)^e < 2^(k+1) := by rw [pow_succ]; linarith
    exact pow_le_pow_right₀ (by norm_num)
      (Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).1 h1))

/-- The other tests read only the launches off the hole I_r, for a dyadic h r. -/
theorem outside_same {U : Readers} {ρ Z D h : ℝ} {S : Scales} {j e : ℕ} {z z' : Copies}
    (he : h * Variables.radius j = Variables.radius e)
    (hs : SameOutside (hole S (Variables.radius j) D h) z z') :
    z ∈ outside U ρ Z D h j ↔ z' ∈ outside U ρ Z D h j := by
  refine forall_congr' fun I => imp_congr_right fun hI => ?_
  have hb (p : Tag) : hole S (Variables.radius j) D h p ≤ (Variables.inner I).toNNReal := by
    unfold hole
    split_ifs
    · rw [he] at hI ⊢
      exact Real.toNNReal_le_toNNReal (inner_of_outer hI)
    · exact zero_le
  have key (k : Bool) : crop I (side I.1 (side k z)) = crop I (side I.1 (side k z')) := by
    refine crop_off ?_ hb
    have h1 := congrArg Prod.fst hs
    have h2 := congrArg Prod.snd hs
    cases k <;> cases I.1
    · exact congrArg Prod.snd h2
    · exact congrArg Prod.fst h2
    · exact congrArg Prod.snd h1
    · exact congrArg Prod.fst h1
  have e : readBand I z = readBand I z' := Prod.ext (key true) (key false)
  simp only [test, Variables.value, mem_ofPred_eq, e]

end TetrominoDeposition.Exchange.Radii
