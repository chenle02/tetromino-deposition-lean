/-
Le Chen. The completed prefix of a strictly ordered decision list. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Adjacent

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

abbrev Ordered (l : List Decision) : Prop := l.Pairwise (fun x y => x.post < y.post)

def past (l : List Decision) (c : Layer) := l.filter fun d => decide (d.post ≤ c)
def later (l : List Decision) (c : Layer) := l.filter fun d => decide (c < d.post)
def delta (l : List Decision) := (l.map Decision.move).sum

variable {l : List Decision} {p : History} {c : Layer}

lemma split_steps (h : Ordered l) (c : Layer) : past l c ++ later l c = l := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    by_cases hc : d.post ≤ c
    · simpa [past,later,hc,not_lt.mpr hc] using congrArg (List.cons d) (ih tail)
    · have hn : past ds c = [] := List.filter_eq_nil_iff.mpr fun e he =>
        by simp [(lt_of_not_ge hc).trans (head e he) |>.not_ge]
      have hl : later ds c = ds := List.filter_eq_self.mpr fun e he =>
        by simp [(lt_of_not_ge hc).trans (head e he)]
      unfold past at hn
      unfold later at hl
      simp [past,later,hc,lt_of_not_ge hc,hn,hl]

lemma traced_past (h : Ordered l) (i : ℤ) (c : Layer) :
    Cell.tracedSites (l.map Decision.move) i
      (l.takeWhile (fun d => decide (d.post ≤ c))).length = i + delta (past l c) := by
  induction l generalizing i with
  | nil => simp [past,delta,Cell.tracedSites]
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    by_cases hc : d.post ≤ c
    · simp only [List.takeWhile_cons,decide_eq_true hc,ite_true,List.length_cons,
        List.map_cons,Cell.tracedSites,ih tail]
      simp [past,delta,hc,add_assoc]
    · have hn : past (d :: ds) c = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · simpa using hc
        · simp [((lt_of_not_ge hc).trans (head e he)).not_ge]
      rw [hn]
      simp [hc,Cell.tracedSites,delta]

lemma site_delta (h : Ordered p.steps) (c : Layer) : p.site c = p.start + delta (past p.steps c) :=
  traced_past h _ _

lemma delta_append (l r : List Decision) : delta (l ++ r) = delta l + delta r := by
  simp [delta]

end TetrominoDeposition.Shells.CuttingPlanarity
