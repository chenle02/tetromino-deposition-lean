/-
Le Chen. Translate a cut at a traced site to sticky units. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapPiecesTrace
public import TetrominoDeposition.Ages.PrefixStopGrid
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {x y k : ℤ} {a t : ℝ} {cs : List ℤ}

lemma gap_route_reward (hn : good (X.N ω))
    (h : Route (X.N ω) (marks (X.B ω)) (X.slab a t).val.1 y
      (Ioc (X.slab a t).val.1 (X.slab a t).val.2) cs x k) :
    ∃ q : ℝ, X.HasScore a t 0 x y ω q ∧ X.d*k - X.drift*t ≤ q := by
  have hs : (k : WithBot ℤ) ≤ X.slabWeight a t x y ω :=
    best_weight hn (X.slab a t).property ⟨cs,h⟩
  obtain ⟨m,hm⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ((WithBot.bot_lt_coe k).trans_le hs))
  rw [← hm,WithBot.coe_le_coe] at hs
  refine ⟨X.d*m-X.drift*t,⟨m,hm.symm,by rw [zero_mul,add_zero]⟩,?_⟩
  exact sub_le_sub (mul_le_mul_of_nonneg_left (Int.cast_le.mpr hs) X.d_pos.le) le_rfl

lemma gap_trace_split (hn : good (X.N ω)) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (h : Route (X.N ω) (marks (X.B ω)) (X.slab a t).val.1 y
      (Ioc (X.slab a t).val.1 (X.slab a t).val.2) cs x k) (j : ℕ) :
    ∃ s ∈ Icc a (a+t), ∃ b d : ℝ,
      X.HasScore a (s-a) 0 x (tracedSites cs y j) ω b ∧
      X.HasScore s (a+t-s) 0 (tracedSites cs y j) y ω d ∧ X.d*k - X.drift*t ≤ b+d := by
  obtain ⟨r,hr,l,e,m,p,hl,he,hk⟩ := gap_trace_cut h (X.slab a t).property j
  rw [X.slab_start, X.slab_finish ha ht] at hr
  obtain ⟨s,hs,hphys⟩ := intermediate_value_Icc (le_add_of_nonneg_right ht)
    X.continuous_physical.continuousOn hr
  have h₁ : (X.slab a (s-a)).val.2 = r := by
    rw [X.slab_finish ha (sub_nonneg.mpr hs.1),add_sub_cancel,hphys]
  have h₂ : (X.slab s (a+t-s)).val.2 = (X.slab a t).val.2 := by
    rw [X.slab_finish (ha.trans hs.1) (sub_nonneg.mpr hs.2),add_sub_cancel,X.slab_finish ha ht]
  obtain ⟨b,hb,hb'⟩ := gap_route_reward (a := a) (t := s-a)
    (x := x) (y := tracedSites cs y j) (k := m) (cs := e) hn (by
      rw [h₁,slab_start]
      rwa [slab_start] at he)
  obtain ⟨d,hd,hd'⟩ := gap_route_reward (a := s) (t := a+t-s)
    (x := tracedSites cs y j) (y := y) (k := p) (cs := l) hn (by
      rw [h₂,slab_start,hphys]
      exact hl)
  refine ⟨s,hs,b,d,hb,hd,?_⟩
  rw [hk,Int.cast_add]
  linarith only [hb',hd']

end TetrominoDeposition.Ages.Diagram
