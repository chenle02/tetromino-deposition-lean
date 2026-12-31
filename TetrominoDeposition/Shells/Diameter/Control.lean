/-
Le Chen. Uniform range and cost control for the lists of contenders. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Data
public import TetrominoDeposition.Shells.Diameter.ControlScale
import TetrominoDeposition.Shells.Diameter.PowerRatios

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

lemma RangeCost.mono {S : Scales} {v : ℝ → ℝ} {s L L' : ℝ} {p : History}
    (h : RangeCost S (v 0) s L p) (hp : S.Physical v) (hs : 0 < s) (hL : L ≤ L') :
    RangeCost S (v 0) s L' p := by
  intro a b ha hb hab t ht
  obtain ⟨h₁,h₂⟩ := h a b ha hb hab ht
  have ht₀ := hs.trans_le ht
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hL (hp.pos t ht₀).le),?_⟩
  intro c d hc hd hca hda
  exact (h₂ c d hc hd hca hda).trans
    (mul_le_mul_of_nonneg_right hL (power_width_pos hp ht₀).le)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)

lemma Data.control {K J e A : ℝ} (hK : 1 ≤ K) (hJ : 1 ≤ J) (he : 0 < e) (hA : 1 ≤ A) :
    ∀ᶠ M : ℝ in atTop, ∀ s : ℝ, D.S.t₀ ≤ s → M ≤ s → ∀ a : ℝ, ∀ n : ℕ, ∀ l : Layout n,
      l.fits (M^J * D.W (s*M)) (K*D.W (s*M)) → ∀ r : Fin n → ℝ,
      D.law.real {ω | ∃ p, Contender (slab a (s*M) (D.read ω)) (l.price r) (D.B s) p ∧
        ¬ RangeCost D.S D.v s (M^e) p} ≤ M^(-A) := by
  obtain ⟨C,k,b,hC,ho⟩ := D.ordinary K hK
  filter_upwards [eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    control_scale hK hJ hA hC he k,control_scale hK hJ hA hC zero_lt_one b]
    with M hc hlog hk hb
  intro s hs hm a n l hl r
  have hM := hC.trans hc
  have hs₀ := zero_lt_one.trans_le (hM.trans hm)
  have h₁ := le_mul_of_one_le_right hs₀.le hM
  have h₂ := Real.one_le_rpow hM (zero_le_one.trans hJ)
  have hy : 1 ≤ (A+1)*Real.log M :=
    one_le_mul_of_one_le_of_one_le (hA.trans (le_add_of_nonneg_right zero_le_one)) hlog
  have h := ho a (s*M) s (M^J) ((A+1)*Real.log M) hs h₁ h₂ hy
  rw [mul_div_cancel_left₀ _ hs₀.ne'] at h
  rw [Real.rpow_one] at hb
  refine le_trans ?_ ((h (hb.trans hm) n l hl r).trans
    (control_noise (zero_lt_one.trans_le hM) hc))
  apply measureReal_mono _ (measure_ne_top D.law _)
  rintro ω ⟨p,hp,hbad⟩
  exact ⟨p,hp,fun hgood => hbad (hgood.mono D.physical hs₀ hk)⟩

end TetrominoDeposition.Shells.Diameter
