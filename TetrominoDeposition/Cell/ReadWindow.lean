/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.SingleArrival

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {a s t : Time} {u : ℝ} {i j : ℤ} {p : Tag}
  {A K : Finset ℤ} {f : Profile ℝ} {e : Bool}

def futureBits (n : Counts) (b : Bits) (s : Time) : Bits :=
  fun p => b (p.1,n p.1 s + p.2)

lemma read_window (hn : good n) (b : Bits) (s t : Time) (f : Profile ℝ) :
    flow realStep n (marks b) s f (s+t) =
      flow realStep (elapsed s n) (marks (futureBits n b s)) 0 f t := by
  funext i
  have he : routes (elapsed s n) (marks (futureBits n b s)) 0 t i =
      routes n (marks b) s (s+t) i := by
    ext ⟨cs,x,q⟩
    have he := (resume_routes hn s (marks b)).2 (initialWindow t) i cs x q
    simp only [initialWindow,add_zero] at he
    exact he
  have l := profile_max (b:=marks b) (s:=s) (t:=s+t) (y:=i) hn f
  have r := profile_max (b:=marks (futureBits n b s)) (s:=0) (t:=t) (y:=i) (elapsed_good hn s) f
  rw [he] at r
  exact l.unique r

def tiltedProfile (n : Counts) (b : Bits) (u : ℝ) (s : Time) (i : ℤ) :=
  lineScore n (marks b) i (initialWindow s) .output u

lemma height_at_cut (hn : good n) (b : Bits) (u : ℝ) (s : Time) :
    withSlope u (tiltedProfile n b u s) =
      flow realStep n (marks b) 0 (fun i => u * i) s := by
  funext i
  simp only [withSlope,tiltedProfile,← affine_height hn,sub_add_cancel]

lemma profile_reset (hn : good n) (b : Bits) (u : ℝ) (s t : Time) :
    withSlope u (tiltedProfile n b u (s+t)) =
      flow realStep (elapsed s n) (marks (futureBits n b s)) 0
        (withSlope u (tiltedProfile n b u s)) t := by
  rw [height_at_cut hn,height_at_cut hn,← read_window hn,
    (flow_evolves reads_real hn (marks b)).2.1 0 s (s+t) bot_le le_self_add]

end TetrominoDeposition.Cell
