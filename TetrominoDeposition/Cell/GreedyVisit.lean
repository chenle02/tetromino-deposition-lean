/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.VisitStair
public import TetrominoDeposition.Graphical.Paths

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

variable {w w' : Set Time} {cs : List ℤ} {q c : ℤ} {X : ClockField}

def allSticky : Bits := fun _ => true

lemma visit_latest {u : Time} {a : ℤ} {g : Mark} (l : Last n (marks allSticky) y w u a g) :
    visitWord n s (c::cs) y w ↔ visitWord n s cs (y+c) (Ioo s u) := by
  constructor
  · rintro ⟨r,hr,hg,ht⟩
    have he := l.maximal r hr (cover_iff.mpr hg)
    exact visit_mono ht (fun _ hv => ⟨hv.1,hv.2.trans_le he⟩)
  · exact fun h => ⟨u,l.mem,cover_iff.mp l.covers,h⟩

lemma empty_visit :
    (∃ x q, Route n (marks allSticky) s y w [] x q) ↔
      visitWord n s [] y w ∧ ¬ visitWord n s [0] y w := by
  constructor
  · rintro ⟨x,q,h⟩
    cases h with
    | stop no =>
      refine ⟨trivial,?_⟩
      rintro ⟨u,hu,hg,_⟩
      exact no u hu (cover_iff.mpr hg)
  · rintro ⟨_,he⟩
    exact ⟨y,0,.stop fun u hu h => he ⟨u,hu,cover_iff.mp h,trivial⟩⟩

lemma latest_route {u : Time} {a : ℤ} {g : Mark} (hn : regular n)
    (l : Last n (marks allSticky) y w u a g) (hc : c ∈ letters) :
    (∃ x q, Route n (marks allSticky) s y w (c::cs) x q) ↔
      ∃ x q, Route n (marks allSticky) s (y+c) (Ioo s u) cs x q := by
  have hg : cell true = g := l.fire.2
  have hya : y = a := by
    have hh := l.hit
    rwa [← hg,(cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hh
  subst a
  constructor
  · rintro ⟨x,q,h⟩
    cases h with
    | step hu hf hit last read tail =>
      obtain ⟨rfl,rfl,rfl⟩ := l.unique hn ⟨hu,hf,hit,last⟩
      exact ⟨_,_,tail⟩
  · rintro ⟨x,q,h⟩
    have he : c ∈ readers g := by rw [← hg,(cell_data _).2.1]; exact hc
    exact ⟨_,_,.step l.mem l.fire l.hit l.maximal he h⟩

end TetrominoDeposition.Cell
