/-
Le Chen. T:sh-order, I10i, P:sh-bar-count V.2 and V.4. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeetingsTarget
public import TetrominoDeposition.Shells.PanelShift.Validity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Graphical Shells Shells.Variables

open PanelShift

variable {p : History} {X Y : Cell.AxisZ} {a b r : ℝ}

lemma slide_layer {x : Layer} (r : ℝ) (hx : IsLayer none x) : IsLayer none (slide r x) := by
  rcases hx with h|h|h
  · exact .inl (congrArg (slide r) h)
  · exact .inr (.inl (congrArg (slide r) h))
  · exact (h.1 rfl).elim

lemma translate_required {X Y : Cell.AxisZ} {x y : Layer} {i : ℤ} {z : Option Cell.Tag}
    (h : ∀ t, a ≤ t → t ≤ b → ∀ k, Launch X t k ↔ Launch Y (t+r) k)
    (hx : before a ≤ x) (hy : y ≤ after b) (hd : Required X none i x y z) :
    Required Y none i (slide r x) (slide r y) z := by
  obtain ⟨t,e,ht,rfl,rfl,rfl⟩ := required_launch hd
  exact .inl ⟨t+r,e,(h t (Prod.Lex.monotone_fst _ _ hx)
    (Prod.Lex.monotone_fst _ _ hy) _).mp ht,rfl,rfl,rfl⟩

lemma translate_clock (h : ∀ t, a ≤ t → t ≤ b → ∀ k, Launch X t k ↔ Launch Y (t+r) k)
    (hp : p.Across X none (before a) (after b)) :
    (carry r p).Across Y none (before (a+r)) (after (b+r)) := by
  have hf : (carry r p).first = before (a+r) := congrArg (slide r) hp.2.1
  have hl : (carry r p).last = after (b+r) := congrArg (slide r) hp.2.2
  refine ⟨⟨slide_layer _ hp.1.1,slide_layer _ hp.1.2.1,slide_le.mpr hp.1.2.2.1,
    carry_ordered r hp.1.2.2.2.1,?_,?_⟩,hf,hl⟩
  · intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hok,hu,x,hx,he⟩ := hp.1.2.2.2.2.1 c hc
    refine ⟨hok,slide_le.mpr hu,slide r x,slide_le.mpr hx,?_⟩
    rw [carry_site]
    exact translate_required h (hp.2.1.symm.trans_le hx) (hu.trans_eq hp.2.2) he
  · intro x y z hx hy hrq
    have hb : ∀ t, a+r ≤ t → t ≤ b+r → ∀ k, Launch Y t k ↔ Launch X (t + -r) k := by
      intro t ht hu k
      have he := h (t + -r) (by linarith) (by linarith) k
      rwa [add_assoc,neg_add_cancel,add_zero,iff_comm] at he
    have hback := translate_required hb (hf.symm.trans_le hx) (hy.trans_eq hl) hrq
    have he : (carry r p).site x = p.site (slide (-r) x) := by rw [← carry_site r p,slide_undo]
    rw [he] at hback
    obtain ⟨d,hd,hy',hz⟩ := hp.1.2.2.2.2.2 _ _ z (lower_pull hx) (upper_pull hy) hback
    refine ⟨PanelShift.entry r d,List.mem_map.mpr ⟨d,hd,rfl⟩,?_,hz⟩
    change slide r d.post = y
    rw [hy',slide_undo]

lemma translate_pay (r : ℝ) (p : History) : pay (carry r p) = pay p := by
  simp only [pay,Bar.historyReward,carry,List.map_map]
  rfl

lemma translate_time (r : ℝ) (x y : Layer) :
    time (slide r y) - time (slide r x) = time y - time x :=
  add_sub_add_right_eq_sub _ _ _

lemma translate_on (r : ℝ) {x : Layer} (h : p.On none x) :
    (carry r p).On none (slide r x) :=
  ⟨slide_layer _ h.1,slide_le.mpr h.2.1,slide_le.mpr h.2.2⟩

lemma translate_cost (r v : ℝ) (p : History) (x y : Layer) :
    cost v ((carry r p).restrict (slide r x) (slide r y)) = cost v (p.restrict x y) := by
  have he : (carry r p).restrict (slide r x) (slide r y) = carry r (p.restrict x y) := by
    unfold History.restrict
    rw [carry_site]
    simp only [carry,List.filter_map]
    have hf : (fun d : Decision => decide (slide r x < d.post ∧ d.post ≤ slide r y)) ∘
        PanelShift.entry r = fun d => decide (x < d.post ∧ d.post ≤ y) := by
      funext d
      simp only [Function.comp_apply,PanelShift.entry,(slide_strict r).lt_iff_lt,slide_le]
    rw [hf]
  rw [he,cost,carry_duration,translate_pay]
  rfl

end TetrominoDeposition.Sh.Upright.Trace.Meet
