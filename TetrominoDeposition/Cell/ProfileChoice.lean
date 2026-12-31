/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.SelectedStep
public import TetrominoDeposition.Cell.MoveTies

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

variable {stay : Bool} {R : Bits} {h : Profile ℝ} {T : Time} {g : Mark}

def bestBranch (n : Counts) (b : Bits) (C : Parents) (stay : Bool) (R : Bits)
    (r : Time) (H : Profile ℝ) (y : ℤ) (w : Set Time) (v : ℝ) : Prop :=
  offer H (selected n C w y) = v ∧
  ∀ q ∈ paths n (marks b) r y w, offer H q = v →
    extremeEnds stay R q.2.1 (selected n C w y).2.1

lemma branch_leaf {H : Profile ℝ} (hn : good n) (hc : Legal b C)
    (hw : BddAbove w) (hsub : ∀ i ∈ w, r < i ∧ Ioo r i ⊆ w)
    (no : ∀ u ∈ w, ¬cover n (marks b) y u) :
    bestBranch n b C stay R r H y w (H y) := by
  have hp : selected n C w y ∈ paths n (marks b) r y w := selected_route hn hc hw hsub _
  rw [paths_leaf no,mem_singleton_iff] at hp
  unfold bestBranch
  rw [hp,paths_leaf no]
  simp [offer,extremeEnds]

lemma branch_node {f H : Profile ℝ} (hn : good n) (hc : Legal b C)
    (hw : BddAbove w) (hsub : ∀ i ∈ w, r < i ∧ Ioo r i ⊆ w)
    (hl : Last n (marks b) y w u y g)
    (hv : ∀ c ∈ readers g, Answer realStep n (marks b) r H (y+c) (Ioo r u) (f c))
    (ih : ∀ c ∈ readers g, bestBranch n b C stay R r H (y+c) (Ioo r u) (f c))
    (hr : Ranked g f (C (y,leftLim (n y) u)) stay (R (y,leftLim (n y) u))) :
    bestBranch n b C stay R r H y w (realStep g 0 f) := by
  let p := (y,leftLim (n y) u)
  have eq := selected_step hn hc hw hsub hl.mem hl.fire.1
    (fun _ hu h => hl.maximal _ hu (cover_iff.mpr h))
  have hg : cell (b p) = g := hl.fire.2
  change selected n C w y = extend (cell (b p)) 0 (C p) (selected n C (Ioo r u) (y+C p)) at eq
  rw [hg] at eq
  unfold bestBranch
  rw [eq]
  constructor
  · rw [offer_extend,(ih _ hr.1).1]
    exact hr.2.1
  · rintro q hq he
    obtain ⟨c,hc',z,hz,eq'⟩ := hl.split_path hn.1 hq
    rw [sub_self] at eq'
    subst q
    have hb := (max_real (hv c hc') hn.1).2 (mem_image_of_mem _ hz)
    obtain ⟨hwin,ht⟩ := winning_child hr hc' hb he
    exact extreme_step hn hc ⟨u,fun _ h => h.2.le⟩ p ht ((ih c hc').2 z hz hwin)

end TetrominoDeposition.Cell
