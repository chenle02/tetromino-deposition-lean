/-
Le Chen. The secant inputs `KSecantsAll` and `KSecantInput` of the
spatial tests from `UniformModulus` and `UniformGap`. Book, Chapter 19 (L:mix-cover).
-/
module

public import TetrominoDeposition.Mix.SecantUniform
public import TetrominoDeposition.Mix.KSecantsAllTarget

@[expose] public section

namespace TetrominoDeposition.Mix

universe v

/-- **ksecants_of.** One pair of constants for every b in (0,1], every fraction and every diagram. -/
theorem ksecants_of (hm : UniformModulus.{v}) (hg : UniformGap.{v}) : KSecantsAll.{v} :=
  uniform_secants hm hg

/-- The case b = 1. -/
theorem ksecant_of (hm : UniformModulus.{v}) (hg : UniformGap.{v}) : KSecantInput.{v} := by
  obtain ⟨P,k,hP,hk,h⟩ := ksecants_of hm hg
  refine ⟨P,k,hP,hk,fun S _ X => ?_⟩
  obtain ⟨u,β,hj⟩ := h S X 1 ⟨one_pos,le_rfl⟩
  refine ⟨u,β,fun j => ?_⟩
  simpa only [Real.one_rpow,mul_one] using hj j

end TetrominoDeposition.Mix
