/- Le Chen. I12b. Axis and script facts adapted from Anchor.Base. -/
module

public import TetrominoDeposition.Sh.UprightEarlyTarget
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting
public import TetrominoDeposition.Cell.ColourJumps
public import TetrominoDeposition.Shells.Diameter.Read
public import TetrominoDeposition.Shells.Diameter.ReadMeas
public import TetrominoDeposition.Shells.Diameter.ReadPair
public import TetrominoDeposition.Shells.Diameter.SpliceJoin
public import TetrominoDeposition.Shells.Variables.Stay
public import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical Shells
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

open CuttingPlanarity

variable {n m : Counts} {a b c : Layer} {p q : History}

lemma zero_regular : regular (0 : Counts) := by
  intro i
  refine ⟨rfl, monotone_const, IsCadlag.const, fun t => ?_, fun _ h => (Nat.not_lt_zero _ h.2).elim⟩
  exact Set.finite_empty.subset fun _ h => (Nat.not_lt_zero _ h.2.2).elim

lemma axis_regular (hn : regular n) : RegularAxis (axis n) :=
  ⟨0,n,full,full,zero_regular,hn,rfl⟩

lemma axis_meas : Measurable axis := by
  refine measurable_const.prodMk (Measurable.of_eval fun z => Measurable.of_eval fun t => ?_)
  exact (measurable_of_countable (fun k : ℕ => (k : ℤ))).comp
    (((Cell.stream_measurable z.2).comp (measurable_id.prodMk (measurable_const (a := full)))).eval.eval)

lemma launch_pre (hn : regular n) (t : Time) (i : ℤ) (e : Bool) :
    Launch (axis n) (-(t : ℝ)) (i,e) ↔ ring n i t ∧ true = e := by
  have h : ¬ 0 < -(t : ℝ) := not_lt.mpr (neg_nonpos.mpr t.2)
  simp only [Launch, axis, ite_eq_right h, abs_neg, abs_of_nonneg (show 0 ≤ (t : ℝ) from t.2), Real.toNNReal_coe,
    Cell.storeField, Cell.fieldOf, Int.toNat_natCast]
  exact Cell.stream_ring hn full e

lemma required (hn : regular n) {i : ℤ} {z : Option Cell.Tag} (hb : b ≤ post 0) :
    Required (axis n) none i a b z ↔
    ∃ t, ring n i t ∧ a = pre t ∧ b = post t ∧ z = some (i,true) := by
  constructor
  · rintro (⟨r,e,hl,rfl,rfl,rfl⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩)
    · have h : r ≤ -(↑(0 : Time) : ℝ) := Prod.Lex.monotone_fst _ _ hb
      let t := (-r).toNNReal
      have hr : r = -(t : ℝ) := by
        simp only [NNReal.coe_zero,neg_zero] at h
        simp [t,Real.coe_toNNReal _ (neg_nonneg.mpr h)]
      rw [hr] at hl ⊢
      obtain ⟨hring,rfl⟩ := (launch_pre hn t i e).mp hl
      exact ⟨t,hring,rfl,rfl,rfl⟩
    · cases h
    · cases h
  · rintro ⟨t,ht,rfl,rfl,rfl⟩
    exact .inl ⟨_,true,(launch_pre hn t i true).mpr ⟨ht,rfl⟩,rfl,rfl,rfl⟩

lemma pre_le_post (t : Time) : pre t ≤ post t := (pre_lt_post _).le

lemma post_zero (t : Time) : post t ≤ post 0 := by
  rcases (show 0 ≤ (t : ℝ) from t.2).eq_or_lt with h|h
  · simp [post,← h]
  · exact Prod.Lex.toLex_le_toLex.mpr (.inl (neg_lt_neg h))

lemma span_pre {s t : Time} (h : s ≤ t) : Span (pre t) (pre s) :=
  ⟨pre_layer _ _, pre_layer _ _, by
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    · exact Prod.Lex.toLex_le_toLex.mpr (.inl (neg_lt_neg h)),
    (pre_le_post _).trans (post_zero _)⟩

lemma step_info (hn : regular n) (hab : Span a b) (hp : path n a b p)
    {d : Decision} (hd : d ∈ p.steps) :
    ∃ t : Time, a ≤ pre t ∧ post t ≤ b ∧ ring n (p.site (pre t)) t ∧
      d.post = post t ∧ d.tag = some (p.site (pre t),true) := by
  obtain ⟨_,hb,c,ha,hr⟩ := hp.1.2.2.2.2.1 d hd
  obtain ⟨t,ht,rfl,he,hz⟩ := (required hn (hb.trans (hp.2.2.trans_le hab.2.2.2))).mp hr
  exact ⟨t,hp.2.1.symm.trans_le ha,he.symm.trans_le (hb.trans_eq hp.2.2),ht,he,hz⟩

lemma whole (d : Data) : Span (pre d.H) (pre 0) := span_pre zero_le

lemma fullSpan (d : Data) : Span (pre d.H) (post 0) :=
  ⟨(whole d).1,post_layer _ _,(whole d).2.2.1.trans (pre_le_post _),le_rfl⟩

abbrev Index := ℤ × ℤ
def atLayer (d : Data) (t : ℝ) (e : Bool) := layer (d.H - t.toNNReal,e)

lemma onLayer {d : Data} {t : ℝ} (ht : t ∈ Ioo 0 (d.H : ℝ)) (e : Bool) :
    IsLayer none (atLayer d t e) ∧ atLayer d t e ∈ Icc (pre d.H) (pre 0) := by
  have he := Real.toNNReal_le_iff_le_coe.mpr ht.2.le
  have h : -((d.H - t.toNNReal : Time) : ℝ) = t - d.H := by
    rw [NNReal.coe_sub he,Real.coe_toNNReal _ ht.1.le]; ring
  have h' : time (atLayer d t e) = t - d.H := by cases e <;> exact h
  refine ⟨?_,Prod.Lex.toLex_le_toLex.mpr (.inl ?_),Prod.Lex.toLex_le_toLex.mpr (.inl ?_)⟩
  · cases e
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · change -(d.H : ℝ) < time (atLayer d t e)
    linarith [ht.1]
  · change time (atLayer d t e) < -(↑(0:Time):ℝ)
    rw [NNReal.coe_zero]
    linarith [ht.2]

end TetrominoDeposition.Sh.Upright.Cuts
