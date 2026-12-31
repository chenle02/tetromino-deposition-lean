/- Le Chen. X3. Read rightmost paths before insertion with the updated suffix scores. -/
module

public import TetrominoDeposition.Sh.VacancyBounds.Backward
public import TetrominoDeposition.Exchange.PriceTable.InsertGood

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.Vacancy.Bounds

open Graphical Shells Anchor CuttingPlanarity

variable {D : Rows} {z i j : ℤ} {a d b u w : ℝ}

variable {n : Counts} {T t : Time} {A B : Sources} {c : Layer} {p q : History}

lemma cut_time {s : ℝ} (h : s ∈ Ioo 0 (T : ℝ)) :
    0 < T - s.toNNReal ∧ face T s.toNNReal = post (T - s.toNNReal) := by
  have ht : s.toNNReal < T := by
    change (s.toNNReal : ℝ) < (T : ℝ)
    rw [Real.coe_toNNReal _ h.1.le]; exact h.2
  exact ⟨tsub_pos_of_lt ht,ite_eq_right (Real.toNNReal_pos.mpr h.1).ne'⟩

lemma face_valid {s : ℝ} (h : s ∈ Ioo 0 (T : ℝ)) :
    IsLayer none (face T s.toNNReal) ∧ face T s.toNNReal ∈ Icc (pre T) (post 0) := by
  rw [(cut_time h).2]
  exact ⟨post_layer _ _,((span_pre (tsub_le_self : T - s.toNNReal ≤ T)).2.2.1).trans (pre_le_post _),post_zero _⟩

lemma inserted_rows (ins : OneRing) (hn : good n) {o : Exchange.Cut}
    (ht : test n T A B o j) :
    let D := atAge n T A B o.1
    ∃ a d, Right D.A (backward j D.H) o.2 a ∧ Right D.B (backward j D.H) (o.2+1) d := by
  intro D
  let r := T - o.1.toNNReal
  let m := Ages.Insert.addRing j r n
  obtain ⟨ho,hq,p,q,⟨hp,hq'⟩,hx,hy,_⟩ := ht
  have hpos : 0 < r := (cut_time ho).1
  have hm : good m := Exchange.PriceTable.InsertChain.good_addRing hn hpos hq
  have hle : r ≤ T := tsub_le_self
  have hc : IsLayer none (pre r) := pre_layer _ _
  have hi : pre r ∈ Icc (pre T) (post 0) :=
    ⟨(span_pre hle).2.2.1,(pre_le_post r).trans (post_zero r)⟩
  have ha := right_score hm hc hi hp hx
  have hb := right_score hm hc hi hq' hy
  change Right (rows m T A B (pre r)).A (rows m T A B (pre r)).H o.2 _ at ha
  change Right (rows m T A B (pre r)).B (rows m T A B (pre r)).H (o.2+1) _ at hb
  obtain ⟨he,_,hw⟩ := ins n m hn hm T r hle j hq
    (fun _ _ => Ages.Insert.ring_add hn.1 hpos hq) A B
  have e : rows m T A B (pre r) = {D with H := backward j D.H} := by
    unfold D atAge
    rw [(cut_time ho).2]
    change rows m T A B (pre r) = { rows n T A B (post r) with
      H := backward j (rows n T A B (post r)).H }
    rw [he]
    exact hw
  rw [e] at ha hb
  exact ⟨_,_,ha,hb⟩

lemma meeting (ins : OneRing) (hn : good n) {o : Exchange.Cut}
    (hy : 0 < Y n T A B o)
    (hr : Ranges (atAge n T A B o.1) o.2) :
    let D := atAge n T A B o.1
    Deficits D o.2 (maximum n T A) (maximum n T B) (1 + 2*localVariation D o.2) ∧
      Interval D o.2 := by
  intro D
  have hex : ∃ j, test n T A B o j := by
    by_contra! h
    simp [Y,h] at hy
  obtain ⟨j,hj⟩ := hex
  obtain ⟨_,_,ha,hb⟩ := inserted_rows ins hn hj
  obtain ⟨hc,hi⟩ := face_valid hj.1
  obtain ⟨u,hu,hs⟩ := inserted_slack (full_opt hn A hc hi) hr (by simp) ha
  obtain ⟨w,hw,ht⟩ := inserted_slack (full_opt hn B hc hi) hr (by simp) hb
  exact ⟨⟨u,w,hu,hw,hs,ht⟩,inserted_interval hr ha hb⟩

end TetrominoDeposition.Sh.Vacancy.Bounds
