/-
Le Chen. I12c. Control the first window of each winning continuation. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gradients.Pieces

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Cuts.Gradient

open Graphical (Counts Time good Clocks)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post Span)
open Witness (Datum)

universe u

variable {n : Counts} {a b c : Layer} {i j x y : ℤ} {d : Data} {S : Scales}
  {p q : History} {H t : Time} {v K R L : ℝ}

variable {k w Q : ℕ} {ρ : ℝ}

def lo (k w : ℕ) : Time := ((k-w:ℕ):Time)

def Front (n : Counts) (k w : ℕ) (x : ℤ) (ρ R : ℝ) : Prop :=
  ∃ p, path n (pre k) (post 0) p ∧ p.start = x ∧
    (∀ q, path n (pre k) (post 0) q → q.start = x → pay q ≤ pay p) ∧
    (k = w → pay p ≤ R) ∧
    ∃ q, path n (pre (lo k w)) (post 0) q ∧ |(q.start:ℝ)-x| ≤ ρ ∧ pay p ≤ R + pay q

def AllFront (n : Counts) (Q w : ℕ) (ρ R : ℝ) :=
  ∀ k : ℕ, w ≤ k → k ≤ Q → ∀ x : ℤ, |(x:ℝ)| ≤ Q → Front n k w x ρ R

lemma front (U : UprightPaths.{u}) (hn : good n) (hwk : w ≤ k)
    (hb : 0 ≤ S.B w) (hρ : K * S.W w ≤ ρ)
    (hR : v*w + K*S.B w ≤ R)
    (he : EntryBounds S v w 1 K n (pre k) (post 0) x none) :
    Front n k w x ρ R := by
  obtain ⟨⟨p,hp,hmax,hcost⟩,hall⟩ := he
  have best (q) (hq : path n (pre k) (post 0) q) (hx : q.start = x) : pay q ≤ pay p :=
    hmax _ ⟨hq,hx,by simp⟩
  have he := hall p hp (fun r hr => (hmax r hr).trans (le_add_of_nonneg_right (by simpa using hb)))
  obtain ⟨hp,hx,_⟩ := hp
  have hd : time (post 0) - time (pre k) = (k:ℝ) := by
    change -(↑(0:Time):ℝ) - -(↑(k:Time):ℝ) = _
    simp
  have h₁ := (pre_span (H := k) (t := lo k w) (by
    exact Nat.cast_le.mpr (Nat.sub_le _ _))).2.2.1
  have h₂ := (terminal (lo k w)).2.2.1
  have hh : time (pre (lo k w)) - time (pre k) = (w:ℝ) := by
    change -(↑(lo k w):ℝ) - -(↑(k:Time):ℝ) = _
    rw [lo,NNReal.coe_natCast,NNReal.coe_natCast,Nat.cast_sub hwk]
    ring
  have h₃ : p.On none (pre k) :=
    ⟨.inl rfl,hp.2.1.le,(terminal k).2.2.1.trans_eq hp.2.2.symm⟩
  have h₄ : p.On none (pre (lo k w)) :=
    ⟨.inl rfl,hp.2.1.trans_le h₁,h₂.trans_eq hp.2.2.symm⟩
  obtain ⟨hc,hm⟩ := he _ _ h₃ h₄ h₁ hh.ge
  have hr := hm _ _ h₄ h₃ ⟨h₁,le_rfl⟩ ⟨le_rfl,h₁⟩
  rw [hh,← hp.2.1,CuttingPlanarity.site_initial hp.1,hx] at hr
  obtain ⟨_,hq,_,_,_,ha⟩ := split_at U hn hp (c := pre (lo k w)) (.inl rfl) ⟨h₁,h₂⟩
  refine ⟨p,hp,hx,best,?_,_,hq,hr.trans hρ,?_⟩
  · rintro rfl
    rw [cost,History.duration,hp.2.1,hp.2.2,hd] at hcost
    linarith only [hR,(abs_le.mp hcost).1]
  · rw [cost,History.duration] at hc
    change |v * (time (pre (lo k w)) - time (pre k)) - _| ≤ _ at hc
    rw [hh] at hc
    linarith only [hR,(abs_le.mp hc).1,ha]

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
