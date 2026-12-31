/-
Le Chen. Uniform width after a fixed fraction of the matching time. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PoissonEstimates.Settings
public import TetrominoDeposition.Ring.PoissonEstimates.Profiles
public import TetrominoDeposition.Ring.PoissonEstimates.Range
public import TetrominoDeposition.Ring.PoissonEstimates.Last
public import TetrominoDeposition.Ring.ConditionalArray.Closure
public import TetrominoDeposition.Ring.Apart.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.PoissonEstimates

open Graphical Crossover
open Lift Returns Passages
attribute [local instance] Lift.wordSpace Lift.wordSingleton

lemma wide.{u} (d : Data) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L₀ : ℕ) (c C : ℝ), 6 ≤ L₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts) (M : Ω → Cell.Bits), Valid d P N M →
        ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ T : ℝ, d.t₀ ≤ T → (d.B T)^2 = (L:ℝ) →
          ∀ t : Time, ε*T ≤ (t:ℝ) →
            bounds c C (∫ ω, widthSq (flat L N M t ω) ∂P) (L:ℝ) := by
  have arr := ((conditionalArray.{u} d.α d.ha).2 d.B d.t₀ d.a d.b d.R d.F d.c d.hr
      d.hab d.hb d.hu d.hF d.hc d.C d.p d.hC d.hp).1
  obtain ⟨m,U,hm,hU,one⟩ := arr 1 le_rfl
  obtain ⟨n,V,_,hV,two⟩ := arr 2 (by norm_num)
  obtain ⟨ℓ₀,hℓ₀,_,succ⟩ :=
    (apart.{u} d.α d.ha).2 d.B d.t₀ d.a d.R d.F d.c d.hr
      d.hF d.hc d.C d.p d.hC d.hp d.δ d.t₁ d.q d.hδ d.hq U hU.le
  let ℓ := min ℓ₀ ε
  have hℓ : 0 < ℓ := lt_min hℓ₀ hε
  obtain ⟨o,D,_,hD,sep⟩ := succ ℓ hℓ (min_le_left _ _)
  refine ⟨max m (max n o), D^2 / 8, V^2, hm.trans (le_max_left _ _),
    by positivity, pow_pos hV _, ?_⟩
  intro Ω _ P _ N M v L _ hL T ht he t hlarge
  obtain ⟨hl,hl'⟩ := max_le_iff.mp hL
  obtain ⟨hl₂,hl₃⟩ := max_le_iff.mp hl'
  have hs := statistics v.hm (hm.trans hl) t
  constructor
  · have hT := zero_lt_one.trans_le (d.hr.1.trans ht)
    let r : Time := ⟨ℓ*T, (mul_pos hℓ hT).le⟩
    have hr : r ≤ t := show ℓ*T ≤ (t:ℝ) from
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hT.le).trans hlarge
    have ratio : (r:ℝ)/T = ℓ := mul_div_cancel_right₀ _ hT.ne'
    obtain ⟨law,hmeas,hi,eq⟩ := last_interval v.hm L t r hr
    have pre := (one Ω P N M v.hm v.pen v.join L hl T ht he 0 (t-r) bot_le).2.2
    simp only [ENNReal.ofReal_one] at pre
    obtain ⟨hz,hmean⟩ := mean_upper pre.1 pre.2
    have far := sep Ω P N M v.hm v.pen v.one v.short L hl₃ T ht he r
      ((half_le_self hℓ.le).trans_eq ratio.symm) ratio.le Ω P _ _ law hmeas hi hz hmean
    rw [div_mul_eq_mul_div]
    apply ((pairWidth.{u} L).2.2 Ω P (flat L N M t) hs.2.2.1).2 (hm.trans hl) D hD.le
    intro x y hxy
    have hA : Real.sqrt (L:ℝ) = d.B T := by
      rw [← he, Real.sqrt_sq (d.hr.2.2.2.1 T ht).le]
    rw [hA]
    refine (far x y hxy).2.trans_eq (integral_congr_ae ?_)
    filter_upwards [eq] with ω hw
    exact congrArg (fun H : Surface L => |H x - H y|) hw
  · have h := (two Ω P N M v.hm v.pen v.join L hl₂ T ht he 0 t bot_le).2.2
    simp only [ENNReal.ofReal_ofNat] at h
    have eq : (fun ω => flatRange (sliceWord L (N ω) (M ω) 0 t)) =ᵐ[P]
        (fun ω => peak (flat L N M t ω) - low (flat L N M t ω)) := by
      filter_upwards [regular_ae v.hm.1] with ω hn
      rw [Separation.from_zero L hn]
      rfl
    have hb : lpNorm (fun ω => flatRange (sliceWord L (N ω) (M ω) 0 t)) 2 P ≤ V * d.B T := h.2
    unfold lpNorm at hb
    rw [eLpNorm_congr_ae eq] at hb
    have hu := width_upper hs (h.1.ae_eq eq) hb
    rwa [mul_pow,he] at hu

end TetrominoDeposition.Ring.PoissonEstimates
