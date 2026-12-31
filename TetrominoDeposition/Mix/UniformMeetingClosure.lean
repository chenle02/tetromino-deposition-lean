/-
Le Chen. Two paths meet, with one constant for every sticky fraction, first on the physical
clock and then in sticky units: L:power-meeting. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Mix.MeetingRewards
public import TetrominoDeposition.Mix.LogTarget
public import TetrominoDeposition.Cell.MeetingNumbers
public import TetrominoDeposition.Ages.BoxOrder
public import TetrominoDeposition.Speed.GainRate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical Cell Retention

universe v

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β : unitInterval} {r T : Time} {u a b η : ℝ} {m : ℕ}

def joinScale : ℝ := 24 * (1 + waitScale)
def joinConstant : ℝ := 200 * joinScale^2

lemma joinScale_large : 24 ≤ joinScale := by
  unfold joinScale
  linarith [waitScale_pos]

lemma joinConstant_pos : 0 < joinConstant := by
  have := joinScale_large
  unfold joinConstant
  positivity

lemma short_cost {k : ℝ} (hk : 0 < k) : Real.exp (-(k/20)) ≤ 20/k := by
  have h := time_saving (k:=k/10) (by positivity)
  rw [show -(k/10)/2 = -(k/20) by ring] at h
  exact h.trans_eq (by field_simp; norm_num)

/-- The estimate with one density of extra launches, for every fraction. -/
lemma join_rate (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (hβ : β = 0 ∨ (β:ℝ) = 1/2) (hrt : 1 ≤ (T:ℝ) - r) (hb : 0 ≤ b) {δ : unitInterval}
    (hs : joinScale*(1+b) ≤ (δ:ℝ) * ((T:ℝ)-r))
    (hη : P.real {ω | lineValue u (parentRecord N B R ω) T 0 ∉ Icc a (a+b)} ≤ η) (m : ℕ) :
    3/4 * P.real {ω | ancestor u r T (parentRecord N B R ω) 0 ≠
        ancestor u r T (parentRecord N B R ω) m} ≤
      20/((T:ℝ)-r) + ((m:ℝ)*(96*(δ:ℝ)^2*((T:ℝ)-r)) + 5*η) := by
  have hrT : r ≤ T := NNReal.coe_le_coe.mp (by linarith)
  have hk : 0 < (T:ℝ) - r := by linarith
  have hW := waitScale_pos
  unfold joinScale at hs
  rcases le_total (α:ℝ) (1/2) with ha|ha
  · have w := stayReward (δ:=δ) h hr ha hβ hrT hb (by nlinarith) u
    refine (w.meeting h hr hrT hη m).trans (add_le_add_left ?_ _)
    positivity
  · have w := stickyReward (δ:=δ) h hr ha hβ hrt hb (by nlinarith) u
    exact (w.meeting h hr hrT hη m).trans (add_le_add_left (short_cost hk) _)

/-- Two paths meet: one constant on the physical clock. -/
theorem physicalMeeting (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (hβ : β = 0 ∨ (β:ℝ) = 1/2) (hrt : 1 ≤ (T:ℝ) - r) (hm : 1 ≤ m) (hb : 0 ≤ b)
    (hη : P.real {ω | lineValue u (parentRecord N B R ω) T 0 ∉ Icc a (a+b)} ≤ η) :
    P.real {ω | ancestor u r T (parentRecord N B R ω) 0 ≠
        ancestor u r T (parentRecord N B R ω) m} ≤
      joinConstant * (η + (m:ℝ)*(1+b)^2/((T:ℝ)-r)) := by
  set k := (T:ℝ) - r with hkd
  have hk : 0 < k := by linarith
  have hη' : 0 ≤ η := measureReal_nonneg.trans hη
  have hK := joinScale_large
  let y := (m:ℝ)*(1+b)^2/k
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : 1/k ≤ y := age_cost hk hm hb
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  change _ ≤ joinConstant * (η + y)
  unfold joinConstant
  rcases lt_or_ge k (joinScale*(1+b)) with hs|hs
  · refine measureReal_le_one.trans ?_
    have h₁ : 1 ≤ joinScale * y := by
      unfold y
      rw [← mul_div_assoc,le_div_iff₀ hk,one_mul]
      refine hs.le.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have : (1+b)^2 ≤ (m:ℝ)*(1+b)^2 := le_mul_of_one_le_left (sq_nonneg _) hm'
      nlinarith
    have h₂ : joinScale * y ≤ joinScale^2 * y :=
      mul_le_mul_of_nonneg_right (by nlinarith) hy
    have h₃ : 0 ≤ joinScale^2 * η := by positivity
    linarith
  let δ : unitInterval := ⟨joinScale*(1+b)/k,div_nonneg (by nlinarith) hk.le,
    (div_le_one hk).mpr hs⟩
  have he : (δ:ℝ) * k = joinScale*(1+b) := div_mul_cancel₀ _ hk.ne'
  have hf := join_rate h hr hβ hrt hb (δ:=δ) he.ge hη m
  have hw : (m:ℝ)*(96*(δ:ℝ)^2*k) = 96*(joinScale^2*y) := by
    change (m:ℝ)*(96*(joinScale*(1+b)/k)^2*k) = 96*(joinScale^2*((m:ℝ)*(1+b)^2/k))
    field_simp
  rw [← hkd,hw,show 20/k = 20*(1/k) by ring] at hf
  have hK' : 1 ≤ joinScale^2 := by nlinarith
  have h₁ : y ≤ joinScale^2*y := le_mul_of_one_le_left hy hK'
  have h₂ : η ≤ joinScale^2*η := le_mul_of_one_le_left hη' hK'
  linarith

/-- L:power-meeting in sticky units, at every slope. -/
theorem uniformMeeting : UniformMeeting.{v} := by
  refine ⟨joinConstant,joinConstant_pos,?_⟩
  intro S _ X β R hβ hR Z u s k hk hks m hm a b η hb hη
  have a0 : (0:ℝ) < X.α := X.pos
  have a1 : (X.α:ℝ) ≤ 1 := X.α.2.2
  have d0 : 0 < X.d := Real.sqrt_pos.2 a0
  have d1 : X.d ≤ 1 := Real.sqrt_le_one.2 a1
  have hd : X.d^2 = X.α := Real.sq_sqrt a0.le
  have e₁ : ((X.physical s : Time) : ℝ) = s/X.α :=
    Real.coe_toNNReal _ (div_nonneg (by linarith) a0.le)
  have e₂ : ((X.physical (s-k) : Time) : ℝ) = (s-k)/X.α :=
    Real.coe_toNNReal _ (div_nonneg (by linarith) a0.le)
  have e₃ : ((X.physical s : Time) : ℝ) - X.physical (s-k) = k/X.α := by
    rw [e₁,e₂]
    ring
  have hk' : 1 ≤ k/X.α := (one_le_div a0).mpr (a1.trans hk)
  have hη₁ : X.law.real {ω | lineValue (u/X.d) (parentRecord X.N X.B R ω) (X.physical s) 0 ∉
      Icc ((a+X.drift*s)/X.d) ((a+X.drift*s)/X.d + b/X.d)} ≤ η := by
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hη
    filter_upwards [(depth_and_good X.clocks.1).2] with ω hn hω hin
    apply hω
    have e : X.score 0 s u 0 ω = X.d * lineValue (u/X.d) (parentRecord X.N X.B R ω)
        (X.physical s) 0 - X.drift*s := by
      have := Ages.Diagram.score_affine (X:=X) hn 0 s u 0
      rw [Int.cast_zero,mul_zero,add_zero,TetrominoDeposition.Speed.slab_zero_eq] at this
      exact this
    rw [e] at hin
    rw [← add_div]
    exact ⟨(div_le_iff₀ d0).mpr (by linarith [hin.1]),(le_div_iff₀ d0).mpr (by linarith [hin.2])⟩
  have key := physicalMeeting X.clocks hR hβ (by rw [e₃]; exact hk') hm
    (div_nonneg hb d0.le) hη₁
  rw [e₃] at key
  refine key.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) joinConstant_pos.le)
  have h₁ : (m:ℝ)*(1+b/X.d)^2/(k/X.α) = (m:ℝ)*(X.d+b)^2/k := by
    rw [← hd]
    field_simp
  rw [h₁]
  have : 0 < k := by linarith
  gcongr

end TetrominoDeposition.Mix
