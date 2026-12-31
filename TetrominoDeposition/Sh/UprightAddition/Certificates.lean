/-
Le Chen. T:sh-order, I11c. Grid certificates for distinct launches. Book, Chapter 20. Adapts
Shells.Transfers.FreeCert, FreeFine and Translate.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Replay
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Interior
open Transfers (free_separate free_accept)
variable {A : Payment} {v a b r x y : ℝ} {X : AxisZ}

def goodCert (A : Payment) (v a b r x y : ℝ) (n : ℕ) (c : BandCert n (certBox n)) : Prop :=
  ∀ Y, RegularAxis Y → GridExact a b n (certBox n) Y →
    Cell.Accepts true c (grid a b n (certBox n) Y) → ∃ p, High A v a b r x y Y p

def freeCert (A : Payment) (v a b r x y z : ℝ) (n : ℕ) : Set (Fin 2 → BandCert n (certBox n)) :=
  {c | Cell.Separate c ∧ goodCert A v a b r x y n (c 0) ∧ goodCert A v a b r x z n (c 1)}

lemma free_fine {v a b r x y z w : ℝ} {X : AxisZ} (hab : a < b) (hv : 0 ≤ v)
    (hx : 0 < x) (hw : w < x) (hX : RegularAxis X) (h : Separate A v a b r x y z X) :
    ∀ᶠ n : ℕ in atTop, GridQuiet a b n X → GridExact a b n (certBox n) X →
      Cell.Succeeds true (freeCert A v a b r w y z n) (fun _ => grid a b n (certBox n) X) := by
  obtain ⟨s,t,hs,ht,hst⟩ := h
  obtain ⟨p,hp,hp',hep⟩ := trim_success hv hx hs
  obtain ⟨q,hq,hq',heq⟩ := trim_success hv hx ht
  have hs' : p.SeparateUses q := by
    unfold History.SeparateUses History.Uses
    rw [hep,heq]
    exact hst
  have hf := (certTimes_finite p).union (certTimes_finite q)
  filter_upwards [certGap_fine hf a b, lift_fine hab hv hw hX hp hp',
    lift_fine hab hv hw hX hq hq'] with n hg h₁ h₂
  intro hquiet he
  let c : Fin 2 → BandCert n (certBox n) := fun i =>
    if i = 0 then pathCert a b n (certBox n) p else pathCert a b n (certBox n) q
  refine ⟨c,⟨free_separate hs' hab hg,h₁ hquiet,h₂ hquiet⟩,?_⟩
  intro i
  fin_cases i
  · exact free_accept hp.1 he
  · exact free_accept hq.1 he

lemma shift_total (A : Payment) (d : ℤ) (p : History) :
    A.total (shiftPath d p) = A.total p := by
  have he : A.points ∘ shiftDecision d = A.points := by
    funext q
    apply A.fixed (shiftDecision d q) q rfl
    cases q with
    | mk post tag move => cases tag <;> rfl
  simp only [Payment.total,shiftPath,List.map_map,he]

private lemma shift_success (d : ℤ) {p : History} (hp : High A v a b r x y X p) :
    High A v a b r x (y-d) (shiftAxis d X) (shiftPath d p) := by
  obtain ⟨hv,ha,hb,hc,hs⟩ := hp
  refine ⟨shift_valid hv d,ha,hb,?_,?_⟩
  · intro c hu
    change |((shiftPath d p).site c : ℝ) - (y-d)| ≤ r
    rw [shift_site,Int.cast_sub,sub_sub_sub_cancel_right]
    exact hc c hu
  · rw [score,shift_total]
    exact hs

lemma success_shift (d : ℤ) :
    (∃ p, High A v a b r x y (shiftAxis d X) p) ↔
      ∃ p, High A v a b r x (y+d) X p := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨shiftPath (-d) p,?_⟩
    simpa only [shift_inverse,Int.cast_neg,sub_neg_eq_add] using shift_success (-d) hp
  · rintro ⟨p,hp⟩
    refine ⟨shiftPath d p,?_⟩
    simpa only [add_sub_cancel_right] using shift_success d hp

end TetrominoDeposition.Sh.A3
