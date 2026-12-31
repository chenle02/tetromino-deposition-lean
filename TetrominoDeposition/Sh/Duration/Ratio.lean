/-
Le Chen. T:sh-order. E:sh-variance-4 and the common choice of the three comparison
constants. D.
-/
module

public import TetrominoDeposition.Sh.AnchorDurationsTarget
public import TetrominoDeposition.Cell.PhysicalScaleRatioIterate

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Duration

open Graphical
universe u
variable {g b b' : ℝ → ℝ} {c C t₀ s t : ℝ}

lemma upper_ratio (hb : ∀ t : ℝ, 0 < t → 0 < b t)
    (hm : AntitoneOn (fun r => b r ^ 2 / r) (Ioi 0))
    (hs : 0 < s) (hst : s ≤ t) : b t / b s ≤ (t / s) ^ (1/2:ℝ) := by
  have ht := hs.trans_le hst
  rw [← Real.sqrt_eq_rpow, Real.le_sqrt (div_nonneg (hb t ht).le (hb s hs).le)
    (div_nonneg ht.le hs.le), div_pow, div_le_div_iff₀ (pow_pos (hb s hs) 2) hs]
  have H := (div_le_div_iff₀ ht hs).mp (hm (show s ∈ Ioi (0:ℝ) from hs) ht hst)
  exact H.trans_eq (mul_comm _ _)

lemma Heights.restrict (H : Heights.{u} b c C t₀)
    (hb : ∀ t : ℝ, 0 < t → 0 < b t) (he : ∀ t : ℝ, 0 < t → b' t = b t)
    (ht₀ : 1 ≤ t₀) {c' T : ℝ} (hc' : c' ≤ c) (ht : t₀ ≤ T) :
    Heights.{u} b' c' C T := by
  intro Ω _ P _ N hN t ht'
  have hs := ht.trans ht'
  have h0 := zero_lt_one.trans_le (ht₀.trans hs)
  have hle := mul_le_mul_of_nonneg_right hc' (hb t h0).le
  obtain ⟨mF,mH,f,F,g,G,h,J⟩ := H Ω P N hN t hs
  dsimp only
  rw [he t h0]
  exact ⟨mF,mH,hle.trans f,F,hle.trans g,G,hle.trans h,J⟩

lemma duration_ratios
    (root : ∀ t : ℝ, 0 < t → 0 < b t ∧ t * (g (1/b t) - g 0) = b t ∧
      ∀ x : ℝ, 0 < x → t * (g (1/x) - g 0) = x → x = b t)
    (hm : StrictMonoOn b (Ioi 0))
    (ha : AntitoneOn (fun r => b r ^ 2 / r) (Ioi 0))
    (hc : 0 < c) (hC : 0 < C) (ht₀ : 1 ≤ t₀) (H : Heights.{u} b c C t₀)
    {J t₂ : ℝ} (hJ : 1 < J) (ht₂ : 1 ≤ t₂)
    (hdbl : ∀ t : ℝ, t₂ ≤ t → 2 * b t < b (J * t)) :
    ∃ a₀ c C t₀ : ℝ, 0 < a₀ ∧ 0 < c ∧ 0 < C ∧ 1 ≤ t₀ ∧
      ∀ y : ℝ → ℝ, Root g y →
        (∀ s t : ℝ, t₀ ≤ s → s ≤ t →
          c * (t / s) ^ a₀ ≤ y t / y s ∧ y t / y s ≤ (t / s) ^ (1 / 2 : ℝ)) ∧
        Heights.{u} y c C t₀ := by
  have hb : ∀ t : ℝ, 0 < t → 0 < b t := fun t ht => (root t ht).1
  obtain ⟨a,c₀,T,ha₀,hc₀,hT,hlo⟩ :=
    Cell.PhysicalScaleRatio.lower_ratio_of_doubling hb hm.monotoneOn hJ ht₂ hdbl
  refine ⟨a,min c c₀,C,max t₀ T,ha₀,lt_min hc hc₀,hC,ht₀.trans (le_max_left _ _),?_⟩
  intro y hy
  have he : ∀ t : ℝ, 0 < t → y t = b t :=
    fun t ht => (root t ht).2.2 _ (hy t ht).1 (hy t ht).2
  refine ⟨?_,H.restrict hb he ht₀ (min_le_left _ _) (le_max_left _ _)⟩
  intro s t hs hst
  have hts := (le_max_right _ _).trans hs
  have hs₀ := zero_lt_one.trans_le (hT.trans hts)
  have ht := hs₀.trans_le hst
  rw [he t ht,he s hs₀]
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hlo s t hts hst),
    upper_ratio hb ha hs₀ hst⟩

end TetrominoDeposition.Sh.Duration
