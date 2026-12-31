/-
Le Chen. Separation of two successive launches on neighbouring columns. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GridStepMesh
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {r e p q ε : ℝ} {n : ℕ}

lemma GridStep.finish_le (h : GridStep (suffixGrid r n) p q)
    (X : Diagram Ω) (hr : 0 ≤ r) (hre : r ≤ e) :
    (X.slab (e-q) (q-p)).val.2 ≤ X.physical e := by
  have hq := (suffixGrid_bounds hr h.right).2.trans hre
  rw [X.slab_finish (sub_nonneg.mpr hq) (sub_nonneg.mpr h.le),
    show e-q+(q-p) = e-p by ring]
  exact X.physical_mono (sub_le_self e (suffixGrid_bounds hr h.left).1)

lemma gridStep_duration (X : Diagram Ω) (hr : 0 ≤ r) (hε : 0 < ε) (e : ℝ) :
    ∀ᶠ n in atTop, ∀ p q, GridStep (suffixGrid r n) p q →
      let w := X.slab (e-q) (q-p)
      (w.val.2 : ℝ) - w.val.1 < ε := by
  filter_upwards [gridStep_mesh hr (mul_pos hε X.pos)] with n h p q hpq
  dsimp only
  rw [slab_start]
  change ((X.physical (e-q) + X.physical (q-p) : Time) : ℝ) - X.physical (e-q) < ε
  rw [NNReal.coe_add,add_sub_cancel_left,physical,Real.coe_toNNReal _
    (div_nonneg (sub_nonneg.mpr hpq.le) X.pos.le)]
  exact (div_lt_iff₀ X.pos).mpr (h p q hpq)

/-- Check each pair of successive sites. The second ring must be strictly
earlier than the first, including when the first lies on the right endpoint. -/
lemma gridStep_rings (hn : regular (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e) (F : Finset ℤ) :
    ∀ᶠ n in atTop, ∀ y ∈ F, ∀ z ∈ Finset.Icc (y-1) (y+1),
      ∀ p q, GridStep (suffixGrid r n) p q →
      let w := X.slab (e-q) (q-p)
      ∀ u ∈ Ioc w.val.1 w.val.2, ring (X.N ω) y u →
        ∀ v ∈ Ioo w.val.1 u, ¬ring (X.N ω) z v := by
  let S (i : ℤ) := {t | t ≤ X.physical e ∧ ring (X.N ω) i t}
  have hf (i : ℤ) : (S i).Finite := (hn i).2.2.2.1 _
  refine (eventually_all_finset F).mpr fun y _ => (eventually_all_finset _).mpr fun z _ => ?_
  have hs : ∀ᶠ n in atTop, ∀ u ∈ S y, ∀ v ∈ S z, v < u →
      ∀ p q, GridStep (suffixGrid r n) p q →
      let w := X.slab (e-q) (q-p)
      (w.val.2 : ℝ) - w.val.1 < (u : ℝ) - v := by
    refine (hf y).eventually_all.mpr fun u _ => (hf z).eventually_all.mpr fun v _ => ?_
    by_cases hv : v < u
    · exact (gridStep_duration X hr (sub_pos.mpr (NNReal.coe_lt_coe.mpr hv)) e).mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hv h).elim
  filter_upwards [hs] with n h p q hpq
  dsimp only
  intro u hu hy v hv hz
  have ht := hu.2.trans (hpq.finish_le X hr hre)
  have hlt := h u ⟨ht,hy⟩ v ⟨hv.2.le.trans ht,hz⟩ hv.2 p q hpq
  exact hlt.not_ge (sub_le_sub (NNReal.coe_le_coe.mpr hu.2) (NNReal.coe_le_coe.mpr hv.1.le))

end Diagram

end TetrominoDeposition.Ages
