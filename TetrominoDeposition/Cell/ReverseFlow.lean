/-
Le Chen. Reading shared parent paths and transforming the input. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ReverseRow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

variable {stay : Bool} {R : Bits} {h : Profile ℝ} {T : Time} {g : Mark}

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
  {H : Ω → Profile ℝ} {F : Ω → Parents} {W : Ω → Set Time}

lemma reverse_answer {a : ℝ} (hy : Answer realStep n (marks b) s h y w a) :
    Answer realStep (reflectCounts n) (marks (reflectBits b)) s
      (fun x => h (-x)) (-y) w a := by
  induction hy with
  | @leaf y w no =>
    have ha : (fun x => h (-x)) (-y) = h y := by simp
    rw [←ha]
    exact .leaf fun u hu hg => no u hu ((reflect_cover n b y u).mp hg)
  | @node y w u i g l f _ ih =>
    have hy : y = i := by
      have hh := l.hit
      rwa [←l.fire.2,marks,(cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hh
    subst i
    have hg : cell (b (y,leftLim (n y) u)) = g := l.fire.2
    subst g
    have ha : Last (reflectCounts n) (marks (reflectBits b)) (-y) w u (-y)
        (cell (b (y,leftLim (n y) u))) :=
      ⟨l.mem,reflect_fire l.fire,by simp [(cell_data _).1],
        fun v hv he => l.maximal v hv ((reflect_cover n b y v).mp he)⟩
    rw [sub_self,← reverse_row,← sub_self (-y)]
    refine .node ha _ (fun c hc => ?_)
    simpa only [neg_add,neg_neg] using ih (-c) (reflect_offsets _ hc).1

lemma reverse_flow (hn : good n) (b : Bits) (s : Time) (h : Profile ℝ)
    (t : Time) (x : ℤ) :
    flow realStep (reflectCounts n) (marks (reflectBits b)) s (fun i => h (-i)) t x =
      flow realStep n (marks b) s h t (-x) := by
  have he := reverse_answer (flow_answer reads_real hn (marks b) s h t (-x))
  rw [neg_neg] at he
  exact he.flow_eq reads_real (regular_reverse hn.1)

end TetrominoDeposition.Cell
