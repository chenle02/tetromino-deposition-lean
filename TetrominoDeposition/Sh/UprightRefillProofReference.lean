/-
Le Chen. T:sh-order, I13 R3. L:sh-i13. Replacing the middle. Adapted from
Sh.Refill.Reference (SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofScores

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Box
open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

variable {Q : Box} {o : Cut} {m n : Counts} {D₀ v L C₁ C₂ δ ε : ℝ} {p : Bool → History}

lemma Framed.marks (hf : Q.Framed) : Q.left ≤ Q.right := by
  apply le_of_lt
  apply lt_time
  change Q.b.1-15*Q.r-Q.d.H < Q.b.1+9*Q.r-Q.d.H
  linarith [hf.positive]

lemma Framed.visitor (hf : Q.Framed) {q : History} {x : Layer} (hx : x ∈ Q.visits q) :
    Q.left < x ∧ x < Q.right := hf.between hx.2

lemma Framed.left_on (hf : Q.Framed) : Q.left ∈ Icc Q.start (pre 0) :=
  ⟨hf.start,hf.marks.trans hf.stop⟩

lemma Framed.right_on (hf : Q.Framed) : Q.right ∈ Icc Q.start (pre 0) :=
  ⟨hf.start.trans hf.marks,hf.stop⟩

lemma mark_cost (hf : Q.Framed) (ho : Q.Original o m v D₀ C₁ δ ε p) (J : Bool) :
    |cost v ((p J).restrict Q.left Q.right)| ≤ C₁*Q.B := by
  have hx := abs_le.mp ho.1
  refine (ho.2.2.2.2.1 J).2 _ _ ⟨pre_layer _ _,?_⟩ ⟨post_layer _ _,?_⟩ hf.marks
  · change |Q.b.1-15*Q.r-Q.d.H+Q.d.H-o.1| ≤ 55*Q.r
    rw [abs_le];constructor <;> linarith [hf.positive]
  · change |Q.b.1+9*Q.r-Q.d.H+Q.d.H-o.1| ≤ 55*Q.r
    rw [abs_le];constructor <;> linarith [hf.positive]

lemma witness_near (hw : WitnessPair Q.d m o L p) (J : Bool) : Q.d.near m J L (p J) := by
  cases J
  · exact hw.2.1.1
  · exact hw.1.1

lemma references (hm : good m) (hn : regular n) (hf : Q.Framed) (ha : Q.Outside m n)
    (ho : Q.Original o m v D₀ C₁ δ ε p) (hw : WitnessPair Q.d m o L p)
    (hL : L ≤ Q.B) (hl : Q.Links m v C₂ p) (J : Bool) :
    ∃ i, Q.Reference m n (listOf Q.d J) v C₁ C₂ (p J) i := by
  have ht : Q.d.near m J L (p J) := witness_near hw J
  obtain ⟨hp,_,⟨i,hi,rfl⟩,_,hu⟩ := (near_iff hm).mp ht
  obtain ⟨h₁,_,h₂,h₃,_⟩ := cut_path (c := Q.left) hp (pre_layer _ _) hf.left_on
  have h₄ := (cut_path (c := Q.right) hp (post_layer _ _) hf.right_on).2.1
  refine ⟨i,hp,h₁,h₄,?_,?_,h₃.trans hi,h₂,?_,hl J⟩
  · exact changed_piece hm.1 hn ha hp (pre_layer _ _) (pre_layer _ _) le_rfl hf.left_on.2 hf.start
      (fun _ h => .inr (hf.visitor h).1.le)
  · exact changed_piece hm.1 hn ha hp (post_layer _ _) (pre_layer _ _) hf.right_on.1 le_rfl hf.stop
      (fun _ h => .inl (hf.visitor h).2)
  · have hc := (abs_le.mp (mark_cost hf ho J)).1
    rw [deficit (Q := Q) hp i v,cost_split (b := Q.left) (c := Q.right) hp (pre_layer _ _) (post_layer _ _)
      hf.start hf.marks hf.stop] at hu
    unfold sides front back start stop
    linarith

end TetrominoDeposition.Sh.Upright.Refill.Box
