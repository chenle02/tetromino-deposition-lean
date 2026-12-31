/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. Replay both
certificates with one retiming, then exhaust the finite grids. Adapted from Shells,
Interior.CertSites, CertPairFine, CompareSpacing.
-/
module

public import TetrominoDeposition.Sh.UprightInteriorProofSpaced

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarIn

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

section Replay

variable {a b v d r w : ℝ} {p q : History} {X Y Z : AxisZ} {f : ℝ → ℝ} {J : Set ℤ}

lemma replay_pair (hs : Spaced v a b r d w X X p q)
    (hy : RegularAxis Y) (hz : RegularAxis Z) (hab : a < b)
    (hf : Placed p Y a b f) (hg : Placed q Z a b f)
    (ho : StrictMonoOn f (certTimes p ∪ certTimes q)) :
    ∃ u s, Spaced v a b r d w Y Z u s := by
  obtain ⟨hp,hpr,hq,hqr,hc⟩ := hs
  obtain ⟨u,hu,hs,he⟩ := BarBand.replay_crossing hp hy hab hf (ho.mono subset_union_left)
  obtain ⟨s,hw,hs',he'⟩ := BarBand.replay_crossing hq hz hab hg (ho.mono subset_union_right)
  have ht : SiteTest (fun x y => |(x:ℝ)-y| ≤ w) a p q :=
    (siteTest_iff hp.1 hq.1 _).mpr hc
  have hr := replay_relation (loose_of_across hp.1) (loose_of_across hq.1)
    hf hg subset_union_left subset_union_right ho ht
  refine ⟨u,s,hu,hs.symm ▸ hpr,hw,hs'.symm ▸ hqr,fun c hcu _ => ?_⟩
  rw [he,he']
  exact hr.at_layer ((crossing_on hu.1).mp hcu).2.1

end Replay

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

open Cell (Succeeds)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ} {a b : ℝ}

lemma jointCompare (h : GridData P f μ) (hc : Cell.CertificateComparison)
    (hab : a < b) (v r d w : ℝ) (n : ℕ) (J : Finset ℤ)
    {B : Set Cell.Copies}
    (hb : ReadsPair (fun X => ∃ p q, Spaced v a b r d w X.1 X.2 p q) B) :
    μ (commonTest (pairCert v a b r d w n J) (grid a b n J)) ≤ (μ.prod μ) B := by
  have := h.bits a b n J
  refine compare_two (A := pairCert v a b r d w n J) hc h.pres (h.meas _ _ _ _) (h.law hab n J)
    (fun _ hh => hh.1) hb.1 ?_
  have he := h.reg.and (h.exactness hab)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,Measure.quasiMeasurePreserving_snd.ae he]
    with ω hx hy c hh hi hj
  exact (hb.2 _ hx.1 hy.1).mpr
    (hh.2 _ _ hx.1 hy.1 ((hx.2 n).2 _) ((hy.2 n).2 _) hi hj)

lemma spacing (h : GridData P f μ) (hc : Cell.CertificateComparison)
    (v : ℝ)
    (hm : ∀ {a b r d w : ℝ} {X : AxisZ}, a < b → RegularAxis X →
      (∃ p q, Spaced v a b r d w X X p q ∧ p.Apart q none) →
      ∀ᶠ n : ℕ in atTop, GridQuiet a b n X → GridExact a b n (certBox n) X →
        Succeeds true (pairCert v a b r d w n (certBox n)) (fun _ => grid a b n (certBox n) X)) :
    SpacingTransfer μ v := by
  intro a b hab r d w _ _
  obtain ⟨A,ha⟩ := apart_spaced_reads v a b r d w
  obtain ⟨B,hb⟩ := spaced_reads v a b r d w
  refine ⟨A,B,ha,hb,?_⟩
  let E := fun n => commonTest (pairCert v a b r d w n (certBox n)) (grid a b n (certBox n))
  refine Selected.patch_limit h.pres A ha.1 E (fun n => common_meas _ (h.meas _ _ _ _)) _
    (Eventually.of_forall fun n => jointCompare h hc hab v r d w n (certBox n) hb) ?_
  filter_upwards [h.reg,h.exactness hab] with ω hx he hw
  filter_upwards [hm hab hx ((ha.2 _ hx).mp hw)] with n hn
  exact hn (he n).1 ((he n).2 _)

/-- The grid producer is the same one used by the band estimate. -/
lemma comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Graphical.Counts} (hn : Graphical.Clocks P N) (v : ℝ) :
    SpacingTransfer (BarBand.law P N) v :=
  spacing (BarBand.grids hn) Cell.certificateComparison v
    (fun hab hx hm => pair_cert_fine hab hx hm)

end TetrominoDeposition.Shells.Interior.BarIn
