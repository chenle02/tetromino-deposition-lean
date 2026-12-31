/- Le Chen. V.4. One unpriced extreme for the whole starting band. -/
module

public import TetrominoDeposition.Sh.CutMass.Site.Faces
public import TetrominoDeposition.Sh.CutMass.Site.Band
public import TetrominoDeposition.Sh.CutMass.InputsTarget
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Site

open Graphical Shells Anchor

open Shells.Variables (Scales)

lemma route {n : Counts} {T : Time} {S : Scales} {κ ε s H : ℝ} {B : Sources}
    (hn : good n) (hB : Band (S.W ((T : ℝ)^(1-κ))) B)
    (ho : ∀ i : ℤ, |(i : ℝ)| ≤ S.W ((T : ℝ)^(1-κ)) →
      |flatPay n T i - flatPay n T 0| ≤ H/4)
    (hH : (T : ℝ)^ε + 2*(H/4) ≤ H) (hs : s ≤ 0.02*(T : ℝ))
    (hmeet : MeetsOften T B s H n) : ThroughSite S T κ ε n := by
  have hT : 0 ≤ (T : ℝ) := T.2
  obtain ⟨q,hq⟩ := extreme_exists hn (full_span T) true B
  refine ⟨q.site (faceAt T (9*(T : ℝ)/20)),?_⟩
  intro A hA
  have meet (p : History) (hp : path n (pre T) (post 0) p)
      (hv : ∃ v, fromList A p v ∧ Vacancy.maximum n T A - v ∈ Icc 0 ((T : ℝ)^ε)) :
      ∃ a b, p.MeetsAt q none a ∧ p.MeetsAt q none b ∧
        faceAt T (2*(T : ℝ)/5) ≤ a ∧ faceAt T (9*(T : ℝ)/20) ∈ Icc a b ∧
        b ≤ faceAt T (49*(T : ℝ)/100) ∧ faceAt T (49*(T : ℝ)/100) ≤ post 0 := by
    have hm := hmeet p hp (close_band hn hB ho hH hA hp hv) true q hq
    obtain ⟨a,ha,h₁⟩ := hm (2*T/5) (9*T/20) (by linarith) (by linarith) (by linarith)
    obtain ⟨b,hb,h₂⟩ := hm (9*T/20) (49*T/100) (by linarith) (by linarith) (by linarith)
    exact ⟨a,b,h₁,h₂,faces ha hb⟩
  constructor
  · intro p hp
    obtain ⟨v,hv,hm⟩ := hp.1.2
    have hz : Vacancy.maximum n T A - v = 0 := sub_eq_zero.mpr hm.csSup_eq
    obtain ⟨a,b,ha,_,_,hc,hr,hu⟩ :=
      meet p hp.1.1 ⟨v,hv,hz.ge,hz.trans_le (Real.rpow_nonneg hT _)⟩
    exact tail_eq hn (full_span T) hp hq ha (span_instant _).1
      ⟨hc.1,hc.2.trans (hr.trans hu)⟩
  · intro p hp hv
    obtain ⟨a,b,ha,hb,hl,hc,hr,hu⟩ := meet p hp hv
    exact replace_between hp hq.1 ha hb hl hc hr hu

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Site
