/-
Le Chen. II, Chapter 20. Square adaptation of Sh.UprightRatiosProofTwoTails.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Tilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Excess

open Cell Endgame Function Cell.PhysicalExcess Cell.PhysicalScaleRatio Gaussian
open scoped ENNReal

lemma start_test {n : Counts} {b : Marks} {t : Time} {x q : ℤ}
    (hq : q ∈ prices n b 0 t x 0) (v B τ : ℝ) :
    ((q:ℝ) - (t:ℝ)*v)/B + τ*(|(x:ℝ)|/B^2) ∈ sqModObjSet n b 0 t v B τ 0 := by
  obtain ⟨cs,hcs⟩ := hq
  have hzero : word n b 0 x (Ioc 0 0) [] x 0 :=
    ⟨⟨_,.stop fun _ hu => (not_lt_of_ge hu.2 hu.1).elim⟩,rfl⟩
  refine ⟨x,0,q,cs,0,false,x,by simpa using hcs,by simp [sq_nonneg],
    ⟨le_rfl,by simp⟩,?_,by simp⟩
  exact ⟨cs,[],q,0,by simpa using hcs,hzero,(List.append_nil _).symm,(zero_add _).symm⟩

lemma tilt_le_bin {Ω : Type*} {N : Ω → Counts} {ω : Ω}
    {t : Time} {v h B H : ℝ} (hn : good (N ω)) (hh : 0 < h) (hb : 0 < B)
    (he : ∀ u : ℝ, u ∈ sqModObjSet (N ω) PhysicalScale.M 0 t v B (h*B) 0 → u ≤ H) :
    h*B * tilted N v h B t 0 ω ≤ H := by
  obtain ⟨x,q,hq,heq⟩ := attain hn (initialWindow t) 0 h
  change score 1 (N ω) Sh.full 0 (initialWindow t) .output h =
      (q:ℝ) + h * ((x:ℝ) - (0:ℤ)) at heq
  rw [Int.cast_zero,sub_zero] at heq
  refine le_trans ?_ (he _ (start_test (t := t) hq v B (h*B)))
  change h * B * ((score 1 (N ω) Sh.full 0 (initialWindow t) .output h -
    (t:ℝ)*v)/(h*B^2)) ≤ _
  rw [heq]
  calc
    _ = ((q:ℝ) - (t:ℝ)*v)/B + h*B*((x:ℝ)/B^2) := by field_simp; ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)) (mul_pos hh hb).le) _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- The coefficient of the normalized score in the bin exponent grows at least
linearly in the piece count. The threshold K is chosen before this count. -/
lemma tilt_upper_tail (hm : Clocks P N)
    {v h a b B C C₁ θ K z : ℝ} {m : ℕ} {t : Time}
    (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) (hB : 0 < B)
    (hC : 0 < C) (h₁ : 0 < C₁) (hθ : 0 < θ)
    (hK : 2 + C₁ ≤ θ*a*K) (hm' : 1 ≤ m) (hz : 1 ≤ z)
    (hr : a*m ≤ h*B^2/b)
    (hbin : ∃ H : Ω → ℝ, Measurable H ∧
      (∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ sqModObjSet (N ω) PhysicalScale.M 0 t v B (h*B) 0 → u ≤ H ω) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((θ/(b/B))*H ω)) ∂P) ≤ ENNReal.ofReal (C*m*C₁^m)) :
    P.real {ω | z*K < tilted N v h B t 0 ω} ≤ C * Real.exp (-z) := by
  obtain ⟨H,hmeas,hdom,hexp⟩ := hbin
  have hk : 0 < K := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hK)
    (mul_pos hθ ha).le
  have hscale : θ*a*m ≤ θ/(b/B)*(h*B) := by
    calc
      _ = θ*(a*m) := mul_assoc _ _ _
      _ ≤ θ*(h*B^2/b) := mul_le_mul_of_nonneg_left hr hθ.le
      _ = _ := by field_simp
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (θ*a*m*(z*K)))
  refine le_trans (bin_markov (by positivity : 0 ≤ C*m*C₁^m) hmeas ?_ hexp)
    (bin_prefactor hC h₁ hm' hz hK)
  filter_upwards [search_event hm,hdom] with ω hω hd hw
  have hu := tilt_le_bin (N := N) (ω := ω) hω.1 hh hB hd
  have hz' := zero_le_one.trans hz
  calc
    _ ≤ θ/(b/B)*(h*B)*(z*K) := mul_le_mul_of_nonneg_right hscale (mul_nonneg hz' hk.le)
    _ = θ/(b/B)*(h*B*(z*K)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (le_of_lt hw) (mul_pos hh hB).le).trans hu) (by positivity)

/-- A single good test bounds the height deficit and, on a flat winner,
the displacement. This supplies the opposite tail at every tilt h b ≥ 1. -/
lemma tilt_lower_tail (hm : Clocks P N) {v h b K z : ℝ} {t : Time}
    (hh : 0 < h) (hb : 0 < b) (hp : 1 ≤ h*b) (hK : 5 ≤ K) (hz : 1 ≤ z) :
    P.real {ω | tilted N v h b t 0 ω < -(z*K)} ≤
      P.real {ω | ¬ tests (N ω) v b z t 0} := by
  refine real_event_le ?_
  filter_upwards [search_event hm] with ω hw hbad htest
  obtain ⟨x,q,⟨cs,hr⟩,he⟩ := attain hw.1 (initialWindow t) 0 0
  have h₁ := htest.1 x 0 q (by simp [sq_nonneg]) ⟨cs,hr⟩
  have h₂ := htest.2
  have h₃ := word_le (p := (cs,x,q)) hw.1 hr h
  simp only [Int.cast_zero,sub_zero,zero_mul,add_zero,NNReal.coe_zero] at h₁ he h₃
  have h₄ : |(x:ℝ)| / (2*b) ≤ 2*z*b := by linarith only [h₁,h₂,he]
  have h₅ := (div_le_iff₀ (by positivity)).mp h₄
  have h₆ := mul_le_mul_of_nonneg_left ((neg_le_abs (x:ℝ)).trans h₅) hh.le
  have hz' := zero_le_one.trans hz
  have h₇ := mul_le_mul_of_nonneg_left hp (mul_nonneg hz' hb.le)
  have h₈ := mul_le_mul_of_nonneg_left hK (show 0 ≤ z*(h*b^2) by positivity)
  apply not_lt_of_ge _ hbad
  change -(z*K) ≤ (score 1 (N ω) Sh.full 0 (initialWindow t) .output h -
    (t:ℝ) * v) / (h*b^2)
  rw [le_div_iff₀ (by positivity)]
  change (q : ℝ) + h * x ≤ score 1 (N ω) Sh.full 0 (initialWindow t) .output h at h₃
  linarith only [h₂,h₃,he,h₆,h₇,h₈]

end Excess

end TetrominoDeposition.Sh.PhysicalScale
