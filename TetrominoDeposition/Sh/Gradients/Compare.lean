/-
Le Chen. I12c. Compare values on both faces via deterministic connection windows. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gradients.Front
public import TetrominoDeposition.Sh.Gradients.Trials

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

def Links (n : Counts) (Q w : ℕ) (ρ : ℝ) :=
  ∀ k : ℕ, k ≤ Q → ∀ y z : ℤ, |(y:ℝ)| ≤ Q → |(z:ℝ)| ≤ 2*Q →
    |(z:ℝ)-y| ≤ ρ+3 → n ∉ miss (lo k w) (w-1) z y

lemma compare (U : UprightPaths.{u}) (hn : good n)
    (hf : AllFront n Q w ρ R) (hl : Links n Q w ρ)
    (hw : 1 ≤ w) (hwQ : w ≤ Q) (hr : ρ ≤ Q)
    (hc : Span c (post 0)) (ht : -time c ≤ Q)
    (hx : |(x:ℝ)| ≤ Q) (hy : |(y:ℝ)| ≤ Q) (hd : |(x:ℝ)-y| ≤ 3)
    (hv : BestPay n c (post 0) x v) (hu : BestPay n c (post 0) y L) :
    v ≤ R + L := by
  let k := max w ⌈-time c⌉₊
  have hwk : w ≤ k := le_max_left _ _
  have hkQ : k ≤ Q := max_le hwQ (Nat.ceil_le.mpr ht)
  have hck : pre k ≤ c := by
    refine before_le ?_
    rw [NNReal.coe_natCast,neg_le]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨p,hp,hx',hb,hp₀,q,hq,hq',ha⟩ := hf k hwk hkQ x hx
  obtain ⟨f,hf',hs,he⟩ := hv.1
  obtain ⟨f',hf'',hs',he'⟩ := pad U hn ⟨.inl rfl,hc.1,hck,hc.2.2.1⟩ hf'
  have h₀ := he.le.trans (he'.trans (hb f' hf'' (hs'.trans hs)))
  by_cases h : k = w
  · obtain ⟨g,hg,_,hu'⟩ := hu.1
    exact (h₀.trans (hp₀ h)).trans (le_add_of_nonneg_right
      ((nonneg U hn hc hg).trans_eq hu'.symm))
  have ht₀ : -time c ≥ 0 := by
    have ht' := time_mono hc.2.2.1
    have hz : time (post 0) = 0 := by simp [post,time,after]
    linarith
  have hk : (k:ℝ) < -time c + 1 := by
    have h' : w < ⌈-time c⌉₊ := lt_of_not_ge fun h' => h (max_eq_left h')
    rw [show k = ⌈-time c⌉₊ from max_eq_right h'.le]
    exact Nat.ceil_lt_add_one ht₀
  let t := lo k w
  have ht' : c ≤ pre (t+(w-1:ℕ)) := by
    apply Prod.Lex.le_iff.mpr
    left
    change time c < -((↑(t+(w-1:ℕ):Time)):ℝ)
    simp only [t,lo,NNReal.coe_add,NNReal.coe_natCast,Nat.cast_sub hwk,Nat.cast_sub hw]
    push_cast
    linarith
  have hh : |(q.start:ℝ)| ≤ 2*Q := by
    have hz := abs_add_le ((q.start:ℝ)-x) x
    rw [sub_add_cancel] at hz
    linarith
  have hz : |(q.start:ℝ)-y| ≤ ρ+3 :=
    (abs_sub_le _ (x:ℝ) _).trans (add_le_add hq' hd)
  obtain ⟨r,hp',hr',hr''⟩ := route U hn (hl k hkQ _ _ hy hh hz)
  obtain ⟨hg,hg',_,hg''⟩ := join U hn hp' hq hr''
  obtain ⟨g',hp'',hs'',hl'⟩ := pad U hn
    ⟨hc.1,.inl rfl,ht',(terminal _).2.2.1⟩ hg
  have hu' := hu.2 (show pay g' ∈ _ from ⟨g',hp'',hs''.trans (hg'.trans hr'),rfl⟩)
  have hh' := nonneg U hn (pre_span le_self_add) hp'
  linarith only [h₀,ha,hg'',hl',hu',hh']

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
