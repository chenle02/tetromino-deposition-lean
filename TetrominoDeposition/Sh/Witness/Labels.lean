/-
Le Chen. T:sh-order, I12c. Strict labels in the two arrival classes. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Witness.Scores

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

namespace Datum

variable (d : Datum)

def A : ℝ := (d.data.left d.o.2).unbotD 0
def B : ℝ := (d.data.right (d.o.2+1)).unbotD 0

def Active := d.data.left d.o.2 = ↑d.A ∧ d.data.right (d.o.2+1) = ↑d.B

def Slack (L : ℝ) : Prop :=
  d.data.M - (d.A + cont d.m d.r d.o.2) ≤ L ∧
  d.data.J - (d.B + cont d.m d.r (d.o.2+1)) ≤ L

end Datum

lemma unbot {a : WithBot ℝ} (ha : a ≠ ⊥) : a = ↑(a.unbotD (0:ℝ)) := by
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp ha
  rw [← hv]
  rfl

lemma active (hp : b ∈ d.data.prices d.o.2) : d.Active :=
  ⟨unbot (ne_bot_of_gt hp.1),unbot (fun e => not_lt_bot (by
    have h := hp.2.1
    rw [e,WithBot.bot_add] at h
    exact h))⟩

lemma reads (hp : b ∈ d.data.prices d.o.2) :
    d.data.arrival b d.o.2 = ↑d.A ∧
    d.data.arrival b (d.o.2+1) = ↑(d.B + b) ∧
    d.data.u d.o.2 b = d.A ∧ d.data.w d.o.2 b = d.B + b := by
  have hu := (max_eq_left hp.1.le).trans (active hp).1
  have hw := (max_eq_right hp.2.1.le).trans
    (congrArg (· + (b : WithBot ℝ)) (active hp).2)
  change d.data.arrival b (d.o.2+1) = ↑(d.B + b) at hw
  refine ⟨hu,hw,?_,?_⟩
  · unfold CutData.u CutData.arrival; rw [hu]; rfl
  · unfold CutData.w; rw [hw]; rfl

lemma has_price {h₀ h₁ : ℝ} (ha : d.Active)
    (h1 : d.data.left (d.o.2+1) + (h₁:WithBot ℝ) < ↑(d.A+h₀))
    (h2 : d.data.right d.o.2 + (h₀:WithBot ℝ) ≤ ↑(d.B+h₁)) :
    (d.data.prices d.o.2).Nonempty := by
  obtain ⟨L,U,hLU,hu,hv⟩ : ∃ L U : ℝ, L < U ∧
      d.data.left (d.o.2+1) ≤ ↑(d.B+L) ∧ d.data.right d.o.2 ≤ ↑(d.A-U) := by
    generalize d.data.left (d.o.2+1) = u at *
    generalize d.data.right d.o.2 = v at *
    cases u with
    | bot =>
      cases v with
      | bot => exact ⟨0,1,one_pos,bot_le,bot_le⟩
      | coe v => exact ⟨d.A-v-1,d.A-v,by linarith,bot_le,by simp⟩
    | coe u =>
      have h1' : u+h₁ < d.A+h₀ := WithBot.coe_lt_coe.mp h1
      cases v with
      | bot => exact ⟨u-d.B,u-d.B+1,by linarith,by simp,bot_le⟩
      | coe v =>
        have h2' : v+h₀ ≤ d.B+h₁ := WithBot.coe_le_coe.mp h2
        exact ⟨u-d.B,d.A-v,by linarith,by simp,by simp⟩
  have he : ∃ b : ℝ, b ∈ Ioo L U ∧ b ∉ ({d.A+3/4-d.B,d.A-d.B-3/4} : Set ℝ) := by
    by_contra! h
    exact (Set.Ioo_infinite hLU) ((by simp : ({d.A+3/4-d.B,d.A-d.B-3/4} : Set ℝ).Finite).subset
      fun b hb => h b hb)
  obtain ⟨b,⟨hl,hr⟩,he⟩ := he
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at he
  have hl' : d.data.right d.o.2 + (b:WithBot ℝ) < d.data.left d.o.2 :=
    (add_le_add_left hv _).trans_lt (by rw [ha.1,← WithBot.coe_add,WithBot.coe_lt_coe]; linarith)
  have hr' : d.data.left (d.o.2+1) < d.data.right (d.o.2+1) + (b:WithBot ℝ) :=
    hu.trans_lt (by rw [ha.2,← WithBot.coe_add,WithBot.coe_lt_coe]; linarith)
  refine ⟨b,hl',hr',?_⟩
  simp only [CutData.u,CutData.w,CutData.arrival,max_eq_left hl'.le,max_eq_right hr'.le]
  rw [ha.1,ha.2,← WithBot.coe_add]
  change d.A + 3/4 ≠ d.B+b ∧ d.B+b+3/4 ≠ d.A
  exact ⟨fun h => he.1 (by linarith),fun h => he.2 (by linarith)⟩

end TetrominoDeposition.Sh.Upright.Witness
