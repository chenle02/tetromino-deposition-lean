/-
Le Chen. Two disjoint free-time words give finite certificates at each lower level. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Transfers.FreeCert
public import TetrominoDeposition.Shells.Transfers.LiftFine
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Interior

lemma free_fine {v a b r x y z w : ℝ} {X : AxisZ} (hab : a < b) (hv : 0 ≤ v)
    (hx : 0 < x) (hw : w < x) (hX : RegularAxis X) (h : TwoUses v a b r x y z X) :
    ∀ᶠ n : ℕ in atTop, GridQuiet a b n X → GridExact a b n (certBox n) X →
      Cell.Succeeds true (freeCert v a b r w y z n) (fun _ => grid a b n (certBox n) X) := by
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

end TetrominoDeposition.Shells.Transfers
