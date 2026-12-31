/-
Le Chen. A countable test for a prescribed list of predecessor offsets. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConfinedLaw.Latest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Confined

open Graphical Lift

/-- Only compare the stamps of visible indices. After taking a launch,
exclude its time from the remaining window, even for a stay. -/
def readSteps (D : Data) (s t : Time) (y : ℤ) :
    List ℤ → ℤ → Set Time → ℤ → Prop
  | [], x, w, q => y = x ∧ q = 0 ∧ ∀ p, ¬active D s t x w p
  | c :: cs, x, w, q =>
    ∃ p, finalIndex D s t x w p ∧ c ∈ readers (Cell.cell p.1) ∧
      readSteps D s t y cs (x+c) (Ioo s (point D s t x p)) (q-weight (Cell.cell p.1) 0 c)

variable {s t : Time} {x y q : ℤ} {w : Set Time} {W : Data → Set Time}

lemma readSteps_meas (cs : List ℤ) (hw : readable s t W) (x y q : ℤ) :
    MeasurableSet {D | readSteps D s t y cs x (W D) q} := by
  induction cs generalizing x W q with
  | nil =>
    simp only [readSteps]
    exact (test_const _).inter ((test_const _).inter
      (test_forall fun p => (active_meas hw x p).compl))
  | cons c cs ih =>
    simp only [readSteps]
    exact test_exists fun p => (finalIndex_meas hw x p).inter ((test_const _).inter
      (ih (readable.earlier s t x p) (x+c) _))

variable {n : Counts} {b : Cell.Bits} {J : Set ℤ}

/-- The confined list itself supplies membership in J at every recursive
call. Thus a candidate path never needs a clock outside the observation. -/
lemma readSteps_iff (hn : regular n) (hw : w ⊆ Ioc s t) {cs : List ℤ}
    (hv : seen x (visits x cs) ⊆ J) :
    readSteps (localData J s t id n b) s t y cs x w q ↔
      Route n (Cell.marks b) s x w cs y q := by
  induction cs generalizing x w q with
  | nil =>
    have hx := hv (show x ∈ seen x (visits x []) by simp [seen])
    rw [readSteps,silent_indices hn hx hw]
    constructor
    · rintro ⟨rfl,rfl,no⟩
      exact .stop no
    · intro hr
      cases hr with
      | stop no => exact ⟨rfl,rfl,no⟩
  | cons c cs ih =>
    rw [visits,seen_cons,insert_subset_iff] at hv
    rw [readSteps]
    have prior {u} (hu : u ∈ w) : Ioo s u ⊆ Ioc s t :=
      fun _ hz => ⟨hz.1,hz.2.le.trans (hw hu).2⟩
    constructor
    · rintro ⟨p,hp,hc,rest⟩
      have hl := index_last hn hv.1 hw hp
      have tail := (ih (prior hl.mem) hv.2).mp rest
      have step := Route.step hl.mem hl.fire hl.hit hl.maximal hc tail
      rwa [sub_self,add_sub_cancel] at step
    · intro hr
      cases hr with
      | @step _ _ u a g _ _ _ z hu hf hit last read tail =>
        rcases hf with ⟨hr,rfl⟩
        rw [Cell.marks,(Cell.cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hit
        subst a
        obtain ⟨p,hp,he,hg⟩ := last_index hn b hv.1 hw hu hr last
        refine ⟨p,hp,by rw [hg]; exact read,?_⟩
        rw [he,hg,sub_self,add_sub_cancel_left]
        exact (ih (prior hu) hv.2).mpr tail

end TetrominoDeposition.Ring.Confined
