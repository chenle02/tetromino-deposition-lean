/-
Le Chen. The displacement tests around a site are a family of local
tests, and `UniformLateRecursion` rests on the range, the tests for the slab and the good
changes only. Book, Chapter 19, L:mix-pair with E:mix-22.
-/
module

public import TetrominoDeposition.Mix.LateClosure
public import TetrominoDeposition.Mix.MeshTests
public import TetrominoDeposition.Mix.SlabTestsProof
public import TetrominoDeposition.Mix.LevelTestsProof

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Cell.Competition (sitesIn mem_sitesIn card_sitesIn)

universe v

theorem calmFamily : CalmFamily.{v} := by
  intro om h0 h1 U q hU
  have hK : 3 ≤ 265 * U := by linarith
  refine ⟨1,265 * U + 265 * U * (1:ℝ)⁻¹ ^ q,3/31/2,q,one_pos,by positivity,by norm_num,
    fun S _ X h R r hh hhR hRU hRr => ?_⟩
  have hR1 : 1 ≤ R := hh.trans hhR
  have hle : R.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.2 hRr
  have t := calm_tests (X := X) (r := r) (n := q) hh one_pos hK h0 h1 (sitesIn 0 (132 * R))
    (fun j => j) (fun _ => r - R.toNNReal) (fun _ => r) (fun _ => R)
    (by
      have := card_sitesIn 0 (ρ := 132 * R) (by linarith)
      calc _ ≤ 2 * (132 * R) + 1 := this
        _ ≤ 265 * R := by linarith
        _ ≤ 265 * (U * h ^ q) := by gcongr
        _ = _ := by ring)
    (fun j _ => ⟨hR1,by linarith,tsub_le_self,le_rfl,by
      rw [NNReal.coe_sub hle, Real.coe_toNNReal _ (by linarith)]; linarith⟩)
  refine (t.imp (Q' := fun i ω => CalmAround R (r - R.toNNReal) r i (132 * R) (eClocks X ω)
    (sNoise X ω)) (ae_of_all _ fun ω k hk z hz => ?_)).boxes
  have := hk (z - k) (mem_sitesIn.2 (by push_cast; simpa using hz))
  rwa [add_sub_cancel] at this

/-- **`UniformLateRecursion`**, from the range, the tests for the slab and the good changes. -/
theorem late_recursion_of (hr : UniformRange.{v}) (ht : UniformSlabTests.{v})
    (hg : UniformGoodChange.{v}) : UniformLateRecursion.{v} :=
  late_recursion (levelTests_of_range hr) ht hg calmFamily

end TetrominoDeposition.Mix
