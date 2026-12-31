/-
Le Chen. Certify the joint layer condition in two records with separate launch requests.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertJoint
public import TetrominoDeposition.Shells.Interior.CertSites
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

lemma pair_cert_fine {a b v r d w : ℝ} {X : AxisZ} (hab : a < b) (hx : RegularAxis X)
    (hm : ∃ p q, Spaced v a b r d w X X p q ∧ p.Apart q none) :
    ∀ᶠ n : ℕ in atTop, GridQuiet a b n X → GridExact a b n (certBox n) X →
      Cell.Succeeds true (pairCert v a b r d w n (certBox n))
        (fun _ => grid a b n (certBox n) X) := by
  obtain ⟨p,q,hs,ha⟩ := hm
  have hp := hs.1.1
  have hq := hs.2.2.1.1
  have hf := (certTimes_finite p).union (certTimes_finite q)
  filter_upwards [certGap_fine hf a b,eventually_gt_atTop (0:ℕ),
      certBox_fine p,certBox_fine q] with n hg hn hp' hq'
  intro ht he
  let c : Fin 2 → BandCert n (certBox n) := fun i =>
    if i = 0 then pathCert a b n (certBox n) p else pathCert a b n (certBox n) q
  refine ⟨c,⟨?_,?_⟩,?_⟩
  · intro u i j hi hj
    have hd := pathCert_disjoint hx hp.1 hq.1 ha hab hg u
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hd hi hj).elim
    · exact (hd hj hi).elim
    · rfl
  · intro Y Z hy hz he₁ he₂ h₁ h₂
    obtain ⟨f,hf,hf'⟩ := place_cert hx hp hp' hab hn ht he₁ h₁
    obtain ⟨g,hh,hh'⟩ := place_cert hx hq hq' hab hn ht he₂ h₂
    obtain ⟨u,hu,hv,ho⟩ := joint_placed (certTimes_disjoint hx hp.1 hq.1 ha) hg hf hh hf' hh'
    exact replay_pair hs hy hz hab hu hv ho
  · intro i
    fin_cases i
    · exact pathCert_accept hp he
    · exact pathCert_accept hq he

end TetrominoDeposition.Shells.Interior
