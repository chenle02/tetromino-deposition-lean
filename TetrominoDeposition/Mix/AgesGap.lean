/-
Le Chen. Units F6 and F7 of plan (c): the inputs of the ages chain with common constants give
the common constants of the gap argument, and so the uniform gap. The order is that of
Ages.Diagram.speed_gap. Book, Chapter 14, L:power-gap-lower.
-/
module

public import TetrominoDeposition.Mix.AgesUniform
public import TetrominoDeposition.Mix.GapRuns

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Ages Ages.Diagram Graphical AgesAll

universe v

/-- **F6 → the hypothesis of F7.** -/
theorem gapInput_of_ages {a γ : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/4)) (hi : UniformAgeInput.{v} a γ)
    (hκ : CurvatureBand.{v} a) (hf : UniformFlatInput.{v}) : UniformGapInput.{v} := by
  obtain ⟨cap,hcap,hall⟩ := all_horizons ha hi hκ
  obtain ⟨ζ,A,b,L,hζ,hA,hb,hL,hr⟩ := flat_ratios hi ha.1 hcap.1 hall
  obtain ⟨d,D,hd,hD,hs⟩ := stationary_bounds hi ha.1 hcap.1 hall hζ hb hL hr hf
  obtain ⟨k,K,hk,hK,hh⟩ := hall (1/8) (by constructor <;> norm_num)
  obtain ⟨⟨h,c,C,hc,hC,hscore⟩,M,_,hM,_,hv⟩ := hi
  obtain ⟨r,t₀,hg,ht,hflat⟩ := hf
  have hcap' : cap ∈ Ioc (0:ℝ) 1 := ⟨hcap.1,by linarith only [hcap.2,ha.2]⟩
  refine ⟨cap,⟨a,γ,c,C,M,k,K,ζ,A,b,L,d,D,ha.1,hcap',hc,hC,hM,hk,hK,hζ,hA,hb,hL,hd,hD⟩,r,t₀,
    hg,ht,?_⟩
  intro S _ X
  obtain ⟨⟨⟨ν,hν⟩,hinv⟩,hinit⟩ := hflat S X
  exact ⟨⟨ν,⟨h,(hscore S X).1,(hscore S X).2.2,(hv S X).2.1,hh S X,hr S X,
    hs le_rfl le_rfl S X,hν,hinv ν hν⟩⟩,hinit⟩

/-- The uniform gap from the inputs of the ages chain. -/
theorem uniformGap_of_ages {a γ : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/4)) (hi : UniformAgeInput.{v} a γ)
    (hκ : CurvatureBand.{v} a) (hf : UniformFlatInput.{v}) : UniformGap.{v} :=
  uniformGap_of (gapInput_of_ages ha hi hκ hf)

end TetrominoDeposition.Mix
