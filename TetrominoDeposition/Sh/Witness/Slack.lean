/-
Le Chen. T:sh-order, I12c. A positive gain forces small ordinary slacks and a bounded
price. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Witness.Gains
public import TetrominoDeposition.Sh.Witness.Glue

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Witness

open Graphical Shells
open Anchor (pre)
open Bar (edgeMarks pval hMax)
open Ages.Insert (addRing)

universe u

variable {n : Counts} {r H s t : Time} {l : Ordered.Offers} {x y z i : ℤ}
  {d : Datum} {a b j K R L : ℝ}

lemma kept_bound (hq : d.Quiet) (h : d.Bounds K R) (b : ℝ) (i : ℤ) (hx : |(x:ℝ)| ≤ K)
    (ha : (a:WithBot ℝ) ≤ d.data.arrival b x) :
    a + cont d.m d.r x - R ≤ d.data.updated i b := by
  obtain ⟨y,hy,hl⟩ := retained hq b i ha
  have hv : cont d.m d.r x - cont d.m d.r y ≤ R :=
    (abs_le.mp (h.2.2.2 x y (by linarith) (by rw [abs_le]; omega))).2
  linarith only [hl,hv]

lemma floor_bound (U : UprightPaths.{u}) (hq : d.Quiet) (h : d.Bounds K R)
    (b : ℝ) (c : Bool) : d.total b - R ≤ d.G b c := by
  have hr := (cut_range hq).2.le
  unfold Datum.total
  apply sub_le_iff_le_add.mpr
  apply max_le
  · apply sub_le_iff_le_add.mp
    obtain ⟨x,v,hv,he⟩ := top_at hq.1 hr d.list
    have hx := occupied U hq h (fun k => .inr ⟨k,rfl⟩) hv
    change d.data.M = _ at he
    rw [he]
    exact kept_bound hq h b _ hx (hv.ge.trans (le_max_left _ _))
  apply sub_le_iff_le_add.mp
  obtain ⟨x,v,hv,he⟩ := top_at hq.1 hr (Exchange.single d.list)
  have hx := occupied U hq h (fun _ => .inl rfl) hv
  rw [high_single] at he
  change d.data.J = _ at he
  rw [he,add_right_comm]
  rw [arr_single] at hv
  exact kept_bound hq h b _ hx
    ((add_le_add_left hv.ge (b:WithBot ℝ)).trans (le_max_right _ _))

lemma ordinary (hq : d.Quiet) (ha : d.Active) :
    d.A + cont d.m d.r d.o.2 ≤ d.data.M ∧
    d.B + cont d.m d.r (d.o.2+1) ≤ d.data.J := by
  have hr := (cut_range hq).2.le
  have hl := val_le hq.1 hr d.list d.o.2
  have hj := val_le hq.1 hr (Exchange.single d.list) (d.o.2+1)
  rw [← high_coe hq.1] at hl hj
  rw [arr_single,high_single] at hj
  rw [show arr d.m d.r d.H d.list d.o.2 = ↑d.A from ha.1,← WithBot.coe_add] at hl
  rw [show quarter (pval d.m edgeMarks d.r d.H (d.o.2+1) d.list.j) = ↑d.B from ha.2,
    ← WithBot.coe_add] at hj
  exact ⟨WithBot.coe_le_coe.mp hl,WithBot.coe_le_coe.mp hj⟩

lemma forced (U : UprightPaths.{u}) (hq : d.Quiet) (h : d.Bounds K R)
    (hp : b ∈ d.data.prices d.o.2) {c : Bool} (hc : 0 < d.diff b c) :
    d.Slack (5*R+5) ∧ |b - (d.data.M - d.data.J)| ≤ 5*R+5 := by
  have hR := h.2.1
  have hn := near_bounds U hq (active hp) h
  obtain ⟨hx,hy,hz⟩ := vac_bounds hp c
  have h₁ := (abs_le.mp (hn d.o.2 _ (by simp) hx)).1
  have h₂ := (abs_le.mp (hn (d.o.2+1) _ (by simp) hx)).1
  obtain ⟨hu,hw⟩ := ordinary hq (active hp)
  have h₃ : d.data.M ≤ d.total b := le_max_left _ _
  have h₄ : d.data.J + b ≤ d.total b := le_max_right _ _
  have h₅ := floor_bound U hq h b c
  unfold Datum.diff Datum.V at hc
  unfold Datum.Slack
  rw [abs_le]
  exact ⟨⟨by linarith only [hR,h₃,h₅,hc,hy,h₁],by linarith only [hR,h₄,h₅,hc,hz,h₂]⟩,
    by constructor <;> linarith only [hR,h₃,h₄,h₅,hc,hy,hz,h₁,h₂,hu,hw]⟩

end TetrominoDeposition.Sh.Upright.Witness
