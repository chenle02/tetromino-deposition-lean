/- Le Chen. V.3. Separate mesh requests and a common increasing replay. Book, Chapters 16 and
20. Adapted from Shells.Interior for the square decision reward. -/
module

public import TetrominoDeposition.Sh.AnchorClose.ReadPair
public import TetrominoDeposition.Sh.PanelBands.Place
public import TetrominoDeposition.Shells.Interior.CertJoint
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.SquareClose
open Shells Shells.Interior
open Cell (AxisZ Tag)
open Shells.Diameter (panel slab)
open Shells.Variables (Scales)

def requests (v a b r d w : ℝ) (n : ℕ) (J : Finset ℤ) : Set (Fin 2 → BandCert n J) :=
  {c | Cell.Separate c ∧ ∀ X Y, RegularAxis X → RegularAxis Y →
    GridExact a b n J X → GridExact a b n J Y →
    Cell.Accepts true (c 0) (grid a b n J X) → Cell.Accepts true (c 1) (grid a b n J Y) →
    ∃ p q, SpacedPair v a b r d w X Y p q}

variable {a b v d r w : ℝ} {p q : History} {X Y Z : AxisZ} {f : ℝ → ℝ}

lemma replay_both (hs : SpacedPair v a b r d w X X p q)
    (hy : RegularAxis Y) (hz : RegularAxis Z) (hab : a < b)
    (hf : Placed p Y a b f) (hg : Placed q Z a b f)
    (ho : StrictMonoOn f (certTimes p ∪ certTimes q)) :
    ∃ u s, SpacedPair v a b r d w Y Z u s := by
  obtain ⟨hp,hpr,hq,hqr,hc⟩ := hs
  obtain ⟨u,hu,hs,he⟩ := PanelBands.replay_crossing hp hy hab hf (ho.mono subset_union_left)
  obtain ⟨s,hw,hs',he'⟩ := PanelBands.replay_crossing hq hz hab hg (ho.mono subset_union_right)
  have ht : SiteTest (fun x y => |(x:ℝ)-y| ≤ w) a p q :=
    (siteTest_iff hp.1 hq.1 _).mpr hc
  have hr := replay_relation (loose_of_across hp.1) (loose_of_across hq.1)
    hf hg subset_union_left subset_union_right ho ht
  refine ⟨u,s,hu,hs.symm ▸ hpr,hw,hs'.symm ▸ hqr,fun c hcu _ => ?_⟩
  rw [he,he']
  exact hr.at_layer ((crossing_on hu.1).mp hcu).2.1

lemma requests_fine {a b v r d w : ℝ} {X : AxisZ} (hab : a < b) (hx : RegularAxis X)
    (hm : ∃ p q, SpacedPair v a b r d w X X p q ∧ p.Apart q none) :
    ∀ᶠ n : ℕ in atTop, GridQuiet a b n X → GridExact a b n (certBox n) X →
      Cell.Succeeds true (requests v a b r d w n (certBox n))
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
    exact replay_both hs hy hz hab hu hv ho
  · intro i
    fin_cases i
    · exact pathCert_accept hp he
    · exact pathCert_accept hq he

end TetrominoDeposition.Sh.SquareClose
