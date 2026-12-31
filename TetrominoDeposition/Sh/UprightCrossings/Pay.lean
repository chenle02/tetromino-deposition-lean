/-
Le Chen. T:sh-order, I13e–g. D2. Splitting and attaining costs, adapted from
Diameter.SpliceCut, SpliceSum and Lines.Attained. Book, Chapter 20. Adapts
Sh.AnchorCrossings.Pay.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Payment
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting
public import TetrominoDeposition.Shells.Lines.Attained

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)

open Diameter (splice_restrict)
open Variables (atSite atSite_finite)
variable {X : AxisZ} {p q : History} {a b c d : Layer}

lemma splice_join_pay (p q : History) : Upright.pay (p.join q) = Upright.pay p + Upright.pay q := by
  simp only [Upright.pay,Bar.historyReward,History.join,List.map_append,List.sum_append,
    Int.cast_add,add_div]

lemma splice_pay_cut (h : Cutting X) (hp : p.Valid X none) (ha : p.On none a) :
    Upright.pay p = Upright.pay (p.restrict p.first a) + Upright.pay (p.restrict a p.last) := by
  rw [← splice_join_pay,h.2.1 p none hp a ha]

lemma splice_nested_pay (p : History) (hac : a ≤ c) (hdb : d ≤ b) :
    Upright.pay ((p.restrict a b).restrict c d) = Upright.pay (p.restrict c d) := by
  have he : ((p.restrict a b).restrict c d).steps = (p.restrict c d).steps := by
    simp only [History.restrict,List.filter_filter]
    apply congrArg (fun f : Decision → Bool => p.steps.filter f)
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    grind
  simp only [Upright.pay,Bar.historyReward,he]

lemma splice_pay (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) :
    Upright.pay p = Upright.pay (p.restrict p.first a) + Upright.pay (p.restrict a b) +
      Upright.pay (p.restrict b p.last) := by
  obtain ⟨hl,hab,hr⟩ := hw
  have hq := (h.1 p none hp p.first b hp.1 hb ⟨le_rfl,hl.trans hab,hr⟩).1.1
  have he := splice_pay_cut h hq (show (p.restrict p.first b).On none a from ⟨ha,hl,hab⟩)
  change Upright.pay (p.restrict p.first b) =
    Upright.pay ((p.restrict p.first b).restrict p.first a) +
    Upright.pay ((p.restrict p.first b).restrict a b) at he
  rw [splice_nested_pay p le_rfl hab,splice_nested_pay p hl le_rfl] at he
  rw [splice_pay_cut h hp (show p.On none b from ⟨hb,hl.trans hab,hr⟩),he]

lemma splice_cost_split (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hc : IsLayer none c)
    (hw : p.Within a c) (hab : a ≤ b) (hbc : b ≤ c) (v : ℝ) :
    cost v (p.restrict a c) = cost v (p.restrict a b) + cost v (p.restrict b c) := by
  have hq := (splice_restrict h hp ha hc hw).1.1
  have he := splice_pay_cut h hq (show (p.restrict a c).On none b from ⟨hb,hab,hbc⟩)
  change Upright.pay (p.restrict a c) =
    Upright.pay ((p.restrict a c).restrict a b) + Upright.pay ((p.restrict a c).restrict b c) at he
  rw [splice_nested_pay p le_rfl hbc,splice_nested_pay p hab le_rfl] at he
  simp only [cost,he]
  dsimp only [History.duration,History.restrict]
  ring

lemma splice_cost_zero (h : Cutting X) (hp : p.Valid X none)
    (ha : p.On none a) (v : ℝ) : cost v (p.restrict a a) = 0 := by
  have he := splice_cost_split h hp ha.1 ha.1 ha.1 ⟨ha.2.1,le_rfl,ha.2.2⟩ le_rfl le_rfl v
  exact (add_left_cancel (he.symm.trans (add_zero _).symm))

theorem length_bound (hx : RegularAxis X) {W : Set ℤ} (hW : W.Finite) (c d : Layer) :
    ∃ B : ℕ, ∀ p : History, p.Valid X none → c ≤ p.first → p.last ≤ d → p.Confined none W →
      p.steps.length ≤ B := by
  classical
  have hU : (⋃ i ∈ W, atSite X c d i).Finite := hW.biUnion fun i _ => atSite_finite hx c d i
  refine ⟨(hU.toFinset.image after).card,fun p hp hc hd hj => ?_⟩
  have hn : (p.steps.map Decision.post).Nodup := by
    refine (List.pairwise_map.mpr hp.2.2.2.1).imp ?_
    exact fun h => ne_of_lt h
  have h₂ : p.steps.length ≤ (hU.toFinset.image after).card := by
    rw [← List.length_map (f := Decision.post),← List.toFinset_card_of_nodup hn]
    refine Finset.card_le_card fun l hl => ?_
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
    obtain ⟨-,hu,b,hb,hr⟩ := hp.2.2.2.2.1 e he
    obtain ⟨t,g,ht,rfl,hpost,-⟩ := Diameter.splice_required.mp hr
    rw [hpost] at hu ⊢
    refine Finset.mem_image.mpr ⟨t,hU.mem_toFinset.mpr ?_,rfl⟩
    refine mem_biUnion (hj (before t) ⟨.inl rfl,hb,
      (Diameter.splice_before_lt_after t).le.trans hu⟩) ?_
    exact ⟨hc.trans hb,hu.trans hd,g,ht⟩
  exact h₂

theorem combine {W : Strip} {l : Datum} {δ : ℝ} (v : ℝ)
    (hp : p.Across X none a b) (hq : q.Across X none b c) (he : p.finish = q.start)
    (tp : W.tube l δ p) (tq : W.tube l δ q) :
    (p.join q).Across X none a c ∧ (p.join q).finish = q.finish ∧
    W.tube l δ (p.join q) ∧ cost v (p.join q) = cost v p + cost v q := by
  have h := hp.2.2.trans hq.2.1.symm
  refine ⟨⟨(join_across hp.1 hq.1 h he).1,hp.2.1,hq.2.2⟩,?_,?_,?_⟩
  · exact join_right hp.1 hq.1 h he hq.1.2.2.1
  · intro i hi
    rcases le_total i p.last with ha | ha
    · rw [join_left hp.1 hq.1 h ha]
      exact tp i ⟨hi.1,hi.2.1,ha⟩
    · have hb := h.symm.trans_le ha
      rw [join_right hp.1 hq.1 h he hb]
      exact tq i ⟨hi.1,hb,hi.2.2⟩
  · rw [cost,cost,cost,splice_join_pay]
    simp only [History.duration,History.join,h]
    ring

theorem tube_restrict {W : Strip} {l : Datum} {δ : ℝ} (hp : p.Valid X none)
    (tp : W.tube l δ p) (hw : p.Within a b) : W.tube l δ (p.restrict a b) := by
  intro i hi
  rw [site_piece hp.2.2.2.1 (show i ∈ Icc a b from hi.2)]
  exact tp i ⟨hi.1,hw.1.trans hi.2.1,hi.2.2.trans hw.2.2⟩

end TetrominoDeposition.Sh.Upright.Crossing
