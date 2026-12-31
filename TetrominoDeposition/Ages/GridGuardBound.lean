/-
Le Chen. One finite set for every suffix of the original box. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GridGuard

@[expose] public section
noncomputable section

open Set Filter

namespace TetrominoDeposition.Ages

open Graphical Cell

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {e r p w V B b : ℝ} {x y : ℤ}

/-- Staying at the starting site on the prefix gives a full reachable pair. -/
lemma HasScore.full_reach (h : X.HasScore (e-p) p w x y ω b)
    (hn : good (X.N ω)) (hp : p ∈ Icc 0 r) (hre : r ≤ e) :
    X.slabWeight (e-r) r x y ω ≠ ⊥ := by
  obtain ⟨k,hk,_⟩ := h
  change X.slabWeight (e-p) p x y ω = ↑k at hk
  rw [suffix_weight X hp.1 (hp.2.trans hre)] at hk
  rw [suffix_weight X (hp.1.trans hp.2) hre]
  exact ne_bot_of_gt (((WithBot.bot_lt_coe k).trans_le hk.ge).trans_le
    (suffix_passage_le hn (X.physical_mono (sub_le_sub le_rfl hp.2))
      (X.physical_mono (sub_le_self _ hp.1))))

lemma finite_suffix_starts (hn : good (X.N ω)) (hre : r ≤ e) (F : Finset ℤ) :
    ∃ D : Finset ℤ, ∀ y ∈ F, ∀ p ∈ Icc 0 r, ∀ x w b,
      X.HasScore (e-p) p w x y ω b → x ∈ D := by
  let S := fun y : ℤ => {x | X.slabWeight (e-r) r x y ω ≠ ⊥}
  have hf (y : ℤ) : (S y).Finite :=
    starts_finite (b := marks (X.B ω)) (y := y) hn (X.slab (e-r) r).property
  have hD := F.finite_toSet.biUnion fun y _ => hf y
  refine ⟨hD.toFinset,?_⟩
  intro y hy p hp x w b hb
  exact hD.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨y,hy,hb.full_reach hn hp hre⟩)

/-- The refinement may depend on the realization and on the fixed rate V.
All slopes in the bounded band and all terminal sites are covered at once. -/
lemma guard_band_eventually (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e)
    (F : Finset ℤ) (V : ℝ) :
    ∀ᶠ n in atTop, ∀ y ∈ F, ∀ w B : ℝ, |w| ≤ 2 → 4 ≤ B →
      X.Guard e w V B (suffixGrid r n) y ω := by
  obtain ⟨D,hD⟩ := finite_suffix_starts hn hre F
  filter_upwards [gridStep_overshoot hn hr hre D V] with n h y hy w B hw hB
  intro s t hst z b hb x c hc
  have hz := hD y hy s (suffixGrid_bounds hr hst.left) z w b hb
  exact (le_abs_self _).trans ((h s t hst z hz x w c hw hc).2.trans hB)

lemma guard_eventually (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e)
    (F : Finset ℤ) (V : ℝ) (hw : |w| ≤ 2) (hB : 4 ≤ B) :
    ∀ᶠ n in atTop, ∀ y ∈ F, X.Guard e w V B (suffixGrid r n) y ω :=
  (guard_band_eventually hn hr hre F V).mono fun _ h y hy => h y hy w B hw hB

end Diagram

end TetrominoDeposition.Ages
