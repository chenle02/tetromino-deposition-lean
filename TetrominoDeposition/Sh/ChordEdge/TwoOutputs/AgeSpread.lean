/-
Le Chen. B4, translating and subdividing the output separation. Book, Chapter 20. Subdivision
adapted from Cell.Edge.Age.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.TwoOutputs.AgeAverage

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs

open Graphical

variable {μ : Measure Mark} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks}
  {v d : ℝ}

/-- Each subdivision takes one integer step of length at most w. -/
lemma age_subdivide {f : ℤ → ℝ} (hsub : ∀ x y, f (x+y) ≤ f x + f y)
    {K : ℝ} (hK : 0 ≤ K) {w : ℕ} (hnear : ∀ x : ℤ, x.natAbs ≤ w → f x ≤ K) :
    ∀ m : ℕ, ∀ x : ℤ, x.natAbs ≤ (m+1)*w → f x ≤ (m+1)*K := by
  intro m
  induction m with
  | zero => intro x hx; simpa using hnear x (by simpa using hx)
  | succ m ih =>
    intro x hx
    have hm : 0 ≤ ((m:ℝ)+1)*K := by positivity
    push_cast
    by_cases h : x.natAbs ≤ w
    · linarith only [hnear x h,hm]
    rw [add_mul,one_mul] at hx
    rcases le_total 0 x with h₁|h₁
    · have h₂ := hsub (x-w) w
      rw [sub_add_cancel] at h₂
      have h₃ : (x-w).natAbs ≤ (m+1)*w := by generalize (m+1)*w = U at hx ⊢; omega
      linarith only [h₂,ih (x-w) h₃,hnear w (by simp)]
    · have h₂ := hsub (x+w) (-w)
      rw [add_neg_cancel_right] at h₂
      have h₃ : (x+w).natAbs ≤ (m+1)*w := by generalize (m+1)*w = U at hx ⊢; omega
      linarith only [h₂,ih (x+w) h₃,hnear (-w) (by simp)]

lemma age_far {f : ℤ → ℝ} (hsub : ∀ x y, f (x+y) ≤ f x + f y)
    {r K : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (hd₁ : d < 1) (hr : 0 < r)
    (hs : 768 ≤ d*r) (hnear : ∀ x : ℤ, |(x:ℝ)| ≤ d*r/384 → f x ≤ K) (x : ℤ) :
    f x ≤ (768/d)*K*(1+|(x:ℝ)|/r) := by
  let w : ℕ := ⌊d*r/384⌋₊
  have hw₀ : d*r/384 < w+1 := Nat.lt_floor_add_one _
  have hw₁ : d*r/768 ≤ w := by linarith
  have hw₂ : (w:ℝ) ≤ d*r/384 := Nat.floor_le (by positivity)
  have hw : 0 < w := by
    have : (0:ℝ) < w := by linarith
    exact_mod_cast this
  have hnear' (y : ℤ) (hy : y.natAbs ≤ w) : f y ≤ K := by
    refine hnear y (le_trans ?_ hw₂)
    rw [← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast hy
  let m := x.natAbs / w
  have hlt := Nat.lt_div_mul_add (a := x.natAbs) hw
  have hm : x.natAbs ≤ (m+1)*w := by rw [add_mul,one_mul]; unfold m; omega
  refine (age_subdivide hsub hK hnear' m x hm).trans ?_
  have hm₁ : (m:ℝ) ≤ |(x:ℝ)|/w := by
    have h := Nat.cast_div_le (α := ℝ) (m := x.natAbs) (n := w)
    rwa [Nat.cast_natAbs,Int.cast_abs] at h
  have hm₂ : |(x:ℝ)|/w ≤ 768/d*(|(x:ℝ)|/r) := by
    calc
      _ ≤ |(x:ℝ)|/(d*r/768) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hw₁
      _ = _ := by field_simp
  have hb : 1 ≤ 768/d := by rw [le_div_iff₀ hd]; linarith
  have hu : (m:ℝ)+1 ≤ 768/d*(1+|(x:ℝ)|/r) := by linarith
  exact (mul_le_mul_of_nonneg_right hu hK).trans_eq (by ring)

/-- The offset b and the horizon H are common to all output pairs. -/
theorem ageSpread [IsProbabilityMeasure μ] (hμ : 0 < chordClock μ) (hc : Inputs μ P N B)
    (hs : Sizes μ P N B v) (hd : 0 < d) (hd₁ : d < 1) (hj : Join μ P N B v d) :
    AgeSpread μ P N B v := by
  obtain ⟨C,hC,hj⟩ := hj (1/4) (by norm_num)
  refine ⟨768/d*(4*(2+C)),by positivity,?_⟩
  filter_upwards [hj,eventually_ge_atTop 1,eventually_ge_atTop (768/d)]
    with r hj hr hr' T hT b hb
  have hr₀ := zero_lt_one.trans_le hr
  have hs' : 768 ≤ d*r := by rw [div_le_iff₀ hd,mul_comm] at hr'; exact hr'
  let M := scale μ P N B v T r
  have hM : 1 ≤ M := ((hs T (hr.trans hT)).2 r ⟨hr,hT⟩).2.2.1
  filter_upwards [age_near hμ hc hs hr hT hb hC,eventually_gt_atTop 0] with H hnear hH
  let z := ⌊(1-d/2)*r⌋
  have hz₀ : (z:ℝ) ≤ (1-d/2)*r := Int.floor_le _
  have hz₁ : (1-d/2)*r < z+1 := Int.lt_floor_add_one _
  have hz : |(z:ℝ)-(1-d/2)*r| ≤ d/16*r/12 :=
    abs_le.mpr (by constructor <;> linarith)
  have hsmall (x : ℤ) (hx : |(x:ℝ)| ≤ d*r/384) :
      ageGap μ P N B b H x 0 ≤ 4*(2+C)*M := by
    have hx' : |((x+z:ℤ):ℝ)-(1-d/2)*r| ≤ d/16*r/12 := by
      push_cast
      obtain ⟨h₁,h₂⟩ := abs_le.mp hx
      exact abs_le.mpr (by constructor <;> linarith)
    have he := ageGap_shift hc b H x 0 z
    rw [zero_add] at he
    rw [← he]
    exact hnear _ _ (hj T hT _ hx') (hj T hT _ hz)
  intro i j
  refine ⟨fun u _ => ((age_int hc (u+b) i).sub (age_int hc (u+b) j)).abs,
    gap_int hμ hc b H i j,?_⟩
  change ageGap μ P N B b H i j ≤ 768/d*(4*(2+C))*M*(1+|(i:ℝ)-j|/r)
  have he := ageGap_shift hc b H (i-j) 0 j
  rw [sub_add_cancel,zero_add] at he
  rw [he]
  have hp : 0 ≤ 4*(2+C)*M := by have := zero_le_one.trans hM; positivity
  refine (age_far (f := fun x => ageGap μ P N B b H x 0) (ageGap_subadd hμ hc b hH) hp hd
    hd₁ hr₀ hs' hsmall (i-j)).trans_eq ?_
  rw [Int.cast_sub]
  ring

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
