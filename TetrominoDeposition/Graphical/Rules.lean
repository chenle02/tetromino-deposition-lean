/-
Finite readers for a single marked update. For a fixed output offset,
a rule taking values in a countable state space is measurable as soon as
the finitely many input coordinates it actually reads are measurable.
-/
module

public import TetrominoDeposition.Graphical.Row

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Graphical

abbrev Rule (A : Type) := Mark → ℤ → Profile A → A

def Reads {A : Type} (F : Rule A) : Prop :=
  ∀ g, ∀ j ∈ footprint g, ∀ v v', (∀ c ∈ readers g, v c = v' c) → F g j v = F g j v'

lemma reads_raise : Reads raise := fun _ j _ _ _ h => raise_eq j h

lemma reads_deposit : Reads deposit := fun _ _ hj _ _ h => deposit_eq hj h

variable {A : Type} {F : Rule A} {g : Mark} {j : ℤ}

lemma Reads.measurable [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (hF : Reads F) (hj : j ∈ footprint g) : Measurable (F g j) := by
  let c : readers g := ⟨j, (marked_offsets g j hj).2.1⟩
  let fill (y : readers g → A) (u : ℤ) := if h : u ∈ readers g then y ⟨u,h⟩ else y c
  let project := fun v : Profile A => fun i : readers g => v i
  have hp : Measurable project := Measurable.of_eval fun _ => measurable_pi_apply _
  have he : F g j = (fun y => F g j (fill y)) ∘ project := by
    funext v
    apply hF g j hj
    exact fun i hi => by simp [fill, hi, project]
  rw [he]
  exact (measurable_of_countable _).comp hp

/-- At an uncovered offset the supplied default is used. -/
def applyMark (F : Rule A) (g : Mark) (j : ℤ) (v : Profile A) (a : A) :=
  if j ∈ footprint g then F g j v else a

lemma measurable_applyMark {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (hF : Reads F) {G : Ω → Mark} {V : Ω → Profile A} {D : Ω → A}
    (hg : Measurable G) (hv : Measurable V) (hd : Measurable D) (j : ℤ) :
    Measurable (fun ω => applyMark F (G ω) j (V ω) (D ω)) := by
  let P := fun ω g => G ω = g
  let f := fun ω g => applyMark F g j (V ω) (D ω)
  have he : (fun ω => applyMark F (G ω) j (V ω) (D ω)) =
      fun ω => pick (P ω) (f ω) (D ω) := by
    funext ω
    exact (pick_eq (f ω) (D ω) (show uniqueAt (P ω) (G ω) from
      ⟨rfl, fun _ h => h.symm⟩)).symm
  rw [he]
  refine measurable_pick (fun g => hg (measurableSet_singleton g)) ?_ hd
  intro g
  unfold f applyMark
  by_cases hj : j ∈ footprint g
  · simp only [ite_eq_left hj]
    exact (hF.measurable hj).comp hv
  · simpa only [ite_eq_right hj] using hd

end TetrominoDeposition.Graphical
