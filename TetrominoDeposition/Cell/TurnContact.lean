/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.OrdinaryState
public import TetrominoDeposition.Cell.ExtraGainClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y V : Pair} {Z W : Board} {p : Race} {h f : Profile ℝ}
  {i j k y c : ℤ} {e : Bool} {x r s a b u δ : ℝ} {A B C D : List Letter} {z : Letter} {w v : List Launch}

lemma turns.with_extra (g : turns y u (keepOrdinary w) (i,e) (keepOrdinary v))
    (b : ℝ) :
    let p := w.foldl send (runPair y u b)
    let h := suffixHeight u v
    let H := (keepOrdinary w ++ (i,e)::keepOrdinary v).foldr readRow (fun j => u*(j:ℝ))
    let x := H 0
    let r := H y - u*y + b
    ¬ shared p.original (readRow (i,e) h) x r ∧
      shared (act p.original i e) h x r := by
  intro p h H x r
  have hf : p.original = applyPair (start y (b-u*y)) (keepOrdinary w) :=
    line_projection w (runPair y u b)
  have hr : r = H y + (b-u*y) := by dsimp only [r]; ring
  rw [hf,hr,← apply_last _ _ (i,e)]
  constructor
  · exact mt (common_split y u (b-u*y) (keepOrdinary w) ((i,e)::keepOrdinary v)).mp g.1
  · have ht := (common_split y u (b-u*y) (keepOrdinary w ++ [(i,e)]) (keepOrdinary v)).mpr g.2
    rw [List.append_assoc,List.singleton_append] at ht
    exact ht

lemma physical_contact (hy : 1 ≤ y)
    (g : turns y u (keepOrdinary w) (i,e) (keepOrdinary v)) (b : ℝ) :
    let p := w.foldl send (runPair y u b)
    let H := (keepOrdinary w ++ (i,e)::keepOrdinary v).foldr readRow (fun j => u*(j:ℝ))
    let x := H 0
    let r := H y - u*y + b
    x ≤ r → r < x+1 → contact p i e (suffixHeight u v) x (r-x) := by
  intro p H x r hxr hr
  have eδ : x+(r-x) = r := by ring
  have hu : Optimal p (readRow (i,e) (suffixHeight u v)) x r := by
    have ht := prefix_optimal hy u b w v i e
    dsimp only at ht
    rw [suffix_cut] at ht
    dsimp only [x,r,H]
    rw [List.foldr_append]
    exact ht
  exact firstShared y hy (b-u*y) w i e _ _ _ (sub_nonneg.mpr hxr)
    ((sub_lt_iff_lt_add').mpr hr) hu.left (by rw [eδ]; exact hu.right)
    (by rw [eδ]; exact (g.with_extra b).1) (by rw [eδ]; exact (g.with_extra b).2)

lemma contact.sites (g : contact p i e h x δ) :
    let k := (send p (some i,e)).cut
    e = true ∧ i-2 ≤ k ∧ k+1 ≤ i+2 := by
  obtain ⟨he,hi,_⟩ := g
  change e = true ∧ i-2 ≤ nextCut (score p.original) p.cut i e ∧
    nextCut (score p.original) p.cut i e + 1 ≤ i+2
  refine ⟨he,?_⟩
  unfold nextCut
  split_ifs <;> omega

end Competition

end TetrominoDeposition.Cell
