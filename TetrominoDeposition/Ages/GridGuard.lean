/-
Le Chen. A bound on every reachable one-step reward and its inheritance. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GridStepOvershoot
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω]

def Guard (X : Diagram Ω) (e w V B : ℝ) (G : Finset ℝ) (y : ℤ) (ω : Ω) : Prop :=
  ∀ s t : ℝ, GridStep G s t → ∀ (z : ℤ) (b : ℝ), X.HasScore (e-s) s w z y ω b →
    ∀ (x : ℤ) (c : ℝ), X.HasScore (e-t) (t-s) w x z ω c → c - (t-s)*V ≤ B

variable {X : Diagram Ω} {ω : Ω} {e p s w V B b c : ℝ} {x y z : ℤ}
  {G G' : Finset ℝ}

lemma HasScore.join_suffix (h : X.HasScore (e-p) p w z y ω b)
    (h' : X.HasScore (e-p-s) s w x z ω c) (hn : good (X.N ω))
    (hp : 0 ≤ p) (hs : s ∈ Icc 0 (e-p)) :
    ∃ a, X.HasScore (e-(p+s)) (p+s) w x y ω a ∧ c+b ≤ a := by
  have hlate : X.HasScore (e-p-s+s) p w z y ω b := by rwa [sub_add_cancel]
  simpa only [show e-p-s = e-(p+s) by ring,add_comm s p] using
    h'.join hlate hn (sub_nonneg.mpr hs.2) hs.1 hp

/-- A bound on the original grid controls every step after restarting
at a reachable site, with the new durations measured from the cut. -/
lemma Guard.inherit (hg : X.Guard e w V B G y ω) (hn : good (X.N ω))
    (hp : p ∈ Icc 0 e) (hb : X.HasScore (e-p) p w z y ω b)
    (hsub : ∀ s ∈ G', s ∈ Icc 0 (e-p))
    (hmove : ∀ s t, GridStep G' s t → GridStep G (p+s) (p+t)) :
    X.Guard (e-p) w V B G' z ω := by
  intro s t hst i a ha x c hc
  obtain ⟨d,hd,_⟩ := hb.join_suffix ha hn hp.1 (hsub s hst.left)
  have h := hg (p+s) (p+t) (hmove s t hst) i d hd x c
  rw [show e-(p+t) = e-p-t by ring,show p+t-(p+s) = t-s by ring] at h
  exact h hc

end Diagram

end TetrominoDeposition.Ages
