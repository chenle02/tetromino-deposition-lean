/-
Le Chen. T:sh-order, I13e–g. D3. Transport both clauses of success, including the
competitors. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Translate.Tube
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

open Insertion

namespace Strip

open PanelShift

def related (q : Strip) (U V : Points) : Prop :=
  ∀ (t : ℝ) (z : Tag), (t,z) ∈ U ↔ (t-q.a,z.1-q.z,z.2) ∈ V

variable {q : Strip} {X Y : AxisZ} {U V : Points} {e σ H : ℝ}
  {k : ℕ} {l : Fin k → Datum}

lemma aligned.success (he : aligned q X Y) (hv : related q U V)
    (hs : q.home.succeeds l e σ H V Y) : q.succeeds l e σ H U X := by
  constructor
  · intro i
    obtain ⟨p,hp,hi,hj,ht,hc⟩ := hs.1 i
    refine ⟨q.away p,⟨he.away hp.1,?_,?_⟩,?_,?_,tube_away ht,?_⟩
    · change slide q.a p.first = _
      rw [hp.2.1,slide_before]
      exact congrArg before (zero_add _)
    · change slide q.a p.last = _
      rw [hp.2.2,slide_before]
      change before (0+q.d*q.r+q.a) = _
      rw [zero_add,add_comm]
    · change p.start - -q.z = _
      rw [hi,sub_neg_eq_add,site_away]
    · rw [away_finish,hj,site_away]
      rfl
    · rw [cost_away]
      exact hc
  · rintro p hp hs' ⟨u,hu,hw⟩ hc
    have hw' : ∃ w ∈ V, (q.back p).Uses w.1 w.2 :=
      ⟨_,(hv _ _).mp hu,uses_back q hw⟩
    obtain ⟨h₁,h₂,i,ht,h₃⟩ := hs.2 (q.back p) (he.back hp) (inStrip_back hs') hw'
      (by rw [cost_back]; exact hc)
    rw [back_first] at h₁
    rw [back_last] at h₂
    rw [cost_back] at h₃
    refine ⟨?_,?_,i,tube_back ht,h₃⟩
    · change time p.first - q.a ≤ 0 + e*q.r at h₁
      linarith only [h₁]
    · change 0+(q.d-e)*q.r ≤ time p.last-q.a at h₂
      linarith only [h₂]

end Strip

end TetrominoDeposition.Sh.Upright.Crossing
