/-
Le Chen. A singleton change replays all histories and stays in the prescribed band. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Draw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

open Common (source single plant)
open Insertion (Code Request Reader Correct Added update)

lemma source_raised {read : Reader} {q : Request} {z : Centre}
    {X : AxisZ} {d : Unit → Code} {b W : ℝ}
    (hc : ∀ Z, RegularAxis Z → Cutting Z) (hb : q.band.span = b)
    (hs : (q.band.sites : Set ℤ) = siteWindow z.2 W)
    (he : Correct read (single q) (source z.1) Finset.univ X d) :
    Raised z b W X (update (source z.1) Finset.univ X d) := by
  obtain ⟨hx,hy,_,_,hf,ha,hl,_⟩ := he
  refine ⟨hx,hy,hc _ hx,hc _ hy,?_,fun t w h => (hl t w).mpr (.inl h),?_⟩
  · have eq : update (source z.1) Finset.univ X d = plant z.1 (d ()) X := by
      exact congrArg (update (source z.1) Finset.univ X)
        (show d = fun _ : Unit => d () from funext fun i => by cases i; rfl)
    rw [eq]
    apply replay_plant hc hx (hf ()).1
    intro t w hw
    have hh := ha () (Finset.mem_univ _) t w hw
    exact ⟨hh.1,hh.2.2.1⟩
  · intro t w hnew hold
    obtain ⟨i,hi,hw⟩ := ((hl t w).mp hnew).resolve_left hold
    have hp := (ha i hi t w hw).2.1
    change t ∈ Ioo z.1 (z.1+q.band.span) ∧ w.1-0 ∈ q.band.sites at hp
    rw [hb,sub_zero] at hp
    rw [← hs]
    exact hp

end TetrominoDeposition.Shells.Count
