/-
Le Chen. The left and right faces, the maximizing route, and monotone translated
ancestry at every time.
-/
module

public import TetrominoDeposition.EveryJar.Ancestry.Translate

@[expose] public section
noncomputable section

set_option autoImplicit false
open Set

namespace TetrominoDeposition.EveryJar.Ancestry
open Graphical

variable {n : Counts} {b : Marks} {t : Time} {y : ℤ}

private lemma initial (hn : good n) (b : Marks) (e : Bool) (y : ℤ) :
    jarSelected n b e 0 y = ([], y) := by
  symm
  apply (trace_iff_selected hn b e (le_refl 0) y [] y).mp
  refine ⟨rfl, fun p hp => ?_⟩
  have hw := window_bounds e 0 hp.2.1
  exact hw.1.not_ge hw.2

private lemma unchanged (hn : good n) (h : ¬cover n b y t) :
    jarAncestor n b true t y = jarAncestor n b false t y := by
  have he : ∀ u, cover n b y u → (u ∈ jarWindow true t ↔ u ∈ jarWindow false t) := by
    intro u hu
    exact ⟨fun hv => ⟨hv.1, hv.2.lt_of_ne (fun eq => h (eq ▸ hu))⟩,
      fun hv => ⟨hv.1, hv.2.le⟩⟩
  exact Line.unique hn.1 ((selected_spec hn b true t y).1.window he)
    (selected_spec hn b false t y).1

private lemma at_launch (hn : good n) {a : ℤ} {g : Mark}
    (hf : fires n b a t g) (y : ℤ) :
    jarAncestor n b true t y =
      jarAncestor n b false t (jarParent a g (shift a (jarValue n b false t)) y) := by
  obtain ⟨_, _, _, h⟩ := (selected_spec hn b true t y).1.rewind hn.1
    (show t ∈ jarWindow true t from ⟨hf.1.1, le_rfl⟩) hf Ioo_subset_Ioc_self
    (fun _ hv _ => hv.2)
  exact Line.unique hn.1 h (selected_spec hn b false t _).1

/-- The order proof uses the common maximizer. Competitors in the last
clause need not respect this choice or the rule for ties. -/
theorem parentPaths : JarParentPaths := by
  intro n hn b
  refine ⟨initial hn b, fun t => ⟨?_, fun _ => unchanged hn, fun _ _ => at_launch hn⟩⟩
  intro e Z
  refine ⟨?_, translated hn b e t, ?_⟩
  · intro y r hyr
    apply Line.ordered hn.1 (selected_spec hn b e t y).1 (selected_spec hn b e t r).1 hyr
    intro u hu s hs
    cases e
    · exact ⟨hs.1, hs.2.trans hu.2⟩
    · exact ⟨hs.1, hs.2.le.trans hu.2⟩
  · intro y p w q
    refine ⟨trace_iff_selected hn b e le_rfl y, (selected_spec hn b e t y).2.1, ?_⟩
    intro cs x v hr
    have hmax := ((value_answer hn b e t y).paths_max hn.1).2.2
    have hb := hmax (mem_image_of_mem _ (show (cs,x,v) ∈ paths n b 0 y w from hr))
    change (0 : ℤ) + v ≤ q at hb
    exact (zero_add v).symm.trans_le hb

end TetrominoDeposition.EveryJar.Ancestry
