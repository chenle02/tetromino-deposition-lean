/-
Le Chen. The second moment at one end of a cut interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TailMoment
public import TetrominoDeposition.Ages.ClockInput
public import TetrominoDeposition.Ages.SlabScore

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

lemma cut_score_tail {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    {k K u r l D ξ : ℝ} (hk : X.KernelInput) (ht : X.Tails k K u r l D ξ)
    (hr : 0 ≤ r) (hl : 0 < l) (hD : 0 < D) (z : ℝ) (hz : 1 ≤ z) :
    X.law.real {ω | z*D < |X.score 0 r u 0 ω - r*X.speed u|} ≤
      2*K * Real.exp (-k*z) := by
  obtain ⟨hi,hj⟩ := ht r le_rfl z hz
  have hu := hi 0 0 le_rfl (by rw [sub_self]; exact (div_pos hD hl).le)
  have hd := hj r ⟨hr,le_rfl⟩
  rw [sub_self] at hd
  rw [mul_assoc, two_mul]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hu hd))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω he
  change z*D < |X.score 0 r u 0 ω - r*X.speed u| at he
  rcases le_total 0 (X.score 0 r u 0 ω - r*X.speed u) with hp | hp
  · rw [abs_of_nonneg hp] at he
    obtain ⟨x,hx⟩ := score_winner (X := X) hω.1 hω.2 0 r u 0
    refine Or.inl ⟨r,⟨hr,le_rfl⟩,0,⟨le_rfl,le_rfl⟩,x,X.score 0 r u 0 ω,?_,?_⟩
    · rwa [sub_self]
    · exact he.trans_le (le_add_of_nonneg_right (mul_nonneg (half_pos hl).le (abs_nonneg _)))
  · rw [abs_of_nonpos hp, neg_sub] at he
    exact Or.inr he

/-- The same allowance applies to any diagram and any duration carrying
the two path tails. Centering here is at the speed line. -/
lemma cut_moment {k K : ℝ} (hc : 0 < k) (hK : 0 < K) :
    ∃ V : ℝ, 0 < V ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {u r l D ξ : ℝ}, X.KernelInput → X.Tails k K u r l D ξ →
      0 ≤ r → 0 < l → 0 < D → Integrable (X.score 0 r u 0) X.law →
      Integrable (fun ω => (X.score 0 r u 0 ω-r*X.speed u)^2) X.law ∧
      (∫ ω, (X.score 0 r u 0 ω-r*X.speed u)^2 ∂X.law) ≤ (V*D)^2 := by
  refine ⟨max K (tailMomentConstant k (2*K)), hK.trans_le (le_max_left _ _), ?_⟩
  intro Ω _ X u r l D ξ hk ht hr hl hD hi
  have hf : Integrable (fun ω => |X.score 0 r u 0 ω - r*X.speed u|) X.law :=
    (hi.sub (integrable_const _)).abs
  obtain ⟨_,hj,_,hm⟩ := tail_moments hf.aemeasurable (Eventually.of_forall fun _ => abs_nonneg _)
    hc hD (cut_score_tail hk ht hr hl hD)
  simp only [sq_abs] at hj hm
  exact ⟨hj, hm.trans (pow_le_pow_left₀ (mul_pos (tailMomentConstant_pos _ _) hD).le
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hD.le) 2)⟩

end TetrominoDeposition.Ages.Diagram
