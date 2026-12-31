/-
Le Chen. Count the two coarse failures, the variation failure and the successful lists.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinApply

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab)
open Variables (Scales)

variable {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω)
  {a t K H L h b x δ : ℝ} {m : ℕ}

private lemma twin_exception (A B : Set Ω) (C E : Set (Ω × Ω))
    (he : ∀ᵐ z ∂D.law.prod D.law, z ∈ E → z.1 ∉ A → z.2 ∉ A → z.1 ∉ B → z ∈ C) :
    (D.law.prod D.law).real E ≤
      D.law.real A + D.law.real A + D.law.real B + (D.law.prod D.law).real C := by
  let V := A ×ˢ (univ : Set Ω)
  let W := (univ : Set Ω) ×ˢ A
  let U := B ×ˢ (univ : Set Ω)
  have hm : (D.law.prod D.law).real E ≤ (D.law.prod D.law).real (V ∪ W ∪ U ∪ C) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [he] with z hz h
    by_cases h₁ : z.1 ∈ A
    · exact .inl (.inl (.inl ⟨h₁,mem_univ _⟩))
    by_cases h₂ : z.2 ∈ A
    · exact .inl (.inl (.inr ⟨mem_univ _,h₂⟩))
    by_cases h₃ : z.1 ∈ B
    · exact .inl (.inr ⟨h₃,mem_univ _⟩)
    exact .inr (hz h h₁ h₂ h₃)
  refine hm.trans ((measureReal_union_le _ _).trans (add_le_add_left ?_ _))
  refine (measureReal_union_le _ _).trans ?_
  have h' := add_le_add_left (measureReal_union_le (μ := D.law.prod D.law) V W)
    ((D.law.prod D.law).real U)
  simpa only [V,W,U,measureReal_prod_prod,probReal_univ,one_mul,mul_one] using h'

lemma twin_failure_bound (hK : 0 ≤ K) (hL : 0 < L)
    (hfit : TwinFit D K H h b x m t) (hq : Quiet D)
    (hf : D.law.real {ω | ¬ PanelFloor (D.read ω) a (m*t) D.v (K*D.W (m*t))
      (H*D.B (m*t))} ≤ δ)
    (hu : D.law.real {ω | ¬ TwinControl (D.read ω) a t D.v (K*D.W (m*t))
      (D.W t) (D.B t) L m} ≤ twinRate K m)
    (hh : (D.law.prod D.law).real
      {z | TwinHit D K (4*(K+L)) h b m a t (twinReadout D z)} ≤ twinRate K m)
    {E : Set Cell.Copies} (he : ReadsPair (fun z => ∃ p q, Spaced D.v a (a+m*t)
      (K*D.W (m*t)) (K*D.B (m*t)) (x*D.W (m*t)) z.1 z.2 p q) E) :
    (D.μ.prod D.μ).real E ≤ δ + δ + twinRate K m + twinRate K m := by
  rw [measureReal_def,← (twin_map D).measure_preimage he.1.nullMeasurableSet]
  refine le_trans (twin_exception D _ _ _ _ ?_) (add_le_add (add_le_add (add_le_add hf hf) hu) hh)
  have h₀ := hq (a+m*t)
  have h₁ := ae_all_iff.mpr fun j : ℕ => hq (a+j*t+t)
  have hs := D.support.and (h₀.and h₁)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae hs] with z hz hz'
  intro he' hA hA' hB
  obtain ⟨p,q,hp⟩ := (he.2 (twinReadout D z) hz.1.1 hz'.1.1).mp he'
  exact twin_apply D hK hL hfit
    ⟨D.cut _ hz.1.1,hz.1.2,not_not.mp hA,fun j _ => hz.2.2 j⟩
    ⟨D.cut _ hz'.1.1,hz'.1.2,not_not.mp hA',fun j _ => hz'.2.2 j⟩
    hz.2.1 hz'.2.1 (not_not.mp hB) hp

end TetrominoDeposition.Shells.Interior
