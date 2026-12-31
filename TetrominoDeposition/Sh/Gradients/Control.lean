/-
Le Chen. I12c. Reach, attained gradients and a single event for all positive cuts. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gradients.Envelope
public import TetrominoDeposition.Sh.Gradients.Evidence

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

open Exchange.Weights (ell)

variable {C₅ C₀ c₀ P₅ : ℝ}

def Bounded (d : Data) (K : ℝ) (n : Counts) :=
  ∀ c, Span (pre d.H) c → ∀ p, path n (pre d.H) c p →
    d.starts p.start → |(p.finish:ℝ)| ≤ K

lemma size_test (U : UprightPaths.{u}) (hs : SizeTails.{u} S) (hC : 2 ≤ C₀) (hc : 0 < c₀) :
    ∃ C c M : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ M ∧ ∀ C₅ : ℝ, C+1 ≤ C₅ →
      ∀ d : Data, M ≤ d.n → d.Allowed S C₀ c₀ →
      Test.{u} (Bounded d (C₅ * d.H)) (C * Real.exp (-c*d.n)) := by
  obtain ⟨C,c,M,h₁,h₂,h₃,h⟩ := hs C₀ c₀ hC hc
  refine ⟨C,c,M,h₁,h₂,h₃,fun C₅ h₅ d hd ha => ?_⟩
  obtain ⟨F,J,hF,hJ,hv,hp⟩ := h d hd ha
  let A := {m | F m + J m ≤ C₅ * d.H}
  refine ⟨A,measurableSet_le (hF.add hJ) measurable_const,?_,?_⟩
  · intro n hn hA a hal p hh hx
    have hs' := hv n hn
    have hj : 0 ≤ J n := by
      obtain ⟨_,_,_,_,_,_,_,_,he⟩ := hs'.2.1
      rw [he]
      positivity
    exact (reach U hn hs' hal hh hx).trans ((le_add_of_nonneg_right hj).trans hA)
  intro Ω _ P _ N hN
  refine le_trans (measureReal_mono ?_)
    (hp Ω P N hN d.n (zero_le_one.trans ha.1))
  intro ω hω
  have hn : C₅*d.H < F (N ω) + J (N ω) := lt_of_not_ge hω
  exact lt_of_lt_of_le (by linarith [mul_le_mul_of_nonneg_right h₅ d.H.coe_nonneg,
    ha.2.1] : C*d.H + d.n < F (N ω) + J (N ω)) (le_max_left _ _)

lemma simultaneous (U : UprightPaths.{u}) (s : Witness.Strict) (pC : Witness.PriceCap)
    (ps : Witness.Paths) (h₀ : 2 ≤ C₀) (h₅ : 1 ≤ C₅) (hP : 0 < P₅)
    (hd : d.Allowed S C₀ c₀) (hn : C₅ + 8 ≤ d.n) (hl : 40 ≤ Real.log (2+d.n))
    (hR : R ≤ Real.log (2+d.n)^P₅)
    (hb : Bounded d (C₅*d.H) n) (he : Every n (radius C₀ d.n) R) :
    d.Simultaneous n C₅ P₅ (P₅+1) := by
  have hK := cover h₀ h₅ hn hd.2.2.1
  have hct : d.Control n (C₅*d.H) (Real.log (2+d.n)^P₅) := by
    intro c hc hc'
    have ht := time_mono hc.2.2.1
    change -(d.H:ℝ) ≤ time c at ht
    have hH : (d.H:ℝ) ≤ C₅*d.H := le_mul_of_one_le_left d.H.coe_nonneg h₅
    obtain ⟨F,hF,hg⟩ := he c hc' (by linarith)
    exact ⟨hb c hc,F,hF,fun i j hi hij => (hg i j (by linarith) hij).trans hR⟩
  exact ⟨hct,consequences U s pC ps hP hd.1 hl hd.2.1
    (mul_nonneg (zero_le_one.trans h₅) d.H.coe_nonneg) hct⟩

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
