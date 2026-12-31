/-
Le Chen. T:sh-order, I10j, P:sh-bar-count V.3. Book, Chapters 16 and 20. The disjoint
decisions certify all k crossings on fine enough grids. Adapted from Shells.Interior, CertDef,
CertReplay, CertSites, CertManyFine.
-/
module

public import TetrominoDeposition.Sh.UprightBandsProofRead
public import TetrominoDeposition.Sh.UprightBandsProofStay
public import TetrominoDeposition.Shells.Interior.CertManyFine

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior.BarBand

open Cell (AxisZ)

def boxCert (v a b d : ℝ) (n : ℕ) (J : Finset ℤ) (c : BandCert n J) : Prop :=
  ∀ X, RegularAxis X → GridExact a b n J X → Cell.Accepts true c (grid a b n J X) →
    ∃ p, BoxCrossing v a b d (J : Set ℤ) X p

def manyCert (v a b d : ℝ) (k n : ℕ) (J : Finset ℤ) : Set (Fin k → BandCert n J) :=
  {c | Cell.Separate c ∧ ∀ i, boxCert v a b d n J (c i)}

variable {a b v d : ℝ} {p : History} {X Y : AxisZ} {f : ℝ → ℝ} {J : Set ℤ}

lemma replay_crossing (hp : Crossing v a b d X p)
    (hy : RegularAxis Y) (hab : a < b) (hf : Placed p Y a b f)
    (ho : StrictMonoOn f (certTimes p)) :
    ∃ u, Crossing v a b d Y u ∧ u.start = p.start ∧ u.site = (replay f p).site := by
  obtain ⟨u,hu,hs,he,hr⟩ := fill ((loose_of_across hp.1).replay_loose hf ho) hy hab
  refine ⟨u,⟨hu,le_trans ?_ hp.2⟩,hs,he⟩
  rw [replay_reward] at hr
  rw [History.bandCost,History.bandCost, Sh.Upright.cost, Sh.Upright.cost,
    Sh.Upright.pay, Sh.Upright.pay,History.duration,History.duration,hu.2.1,hu.2.2,hp.1.2.1,hp.1.2.2]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (Int.cast_le.mpr hr) (by norm_num)) _

lemma replay_box (hp : BoxCrossing v a b d J X p)
    (hy : RegularAxis Y) (hab : a < b) (hf : Placed p Y a b f)
    (ho : StrictMonoOn f (certTimes p)) : ∃ u, BoxCrossing v a b d J Y u := by
  obtain ⟨u,hu,_,he⟩ := replay_crossing hp.1 hy hab hf ho
  have ht : SiteTest (fun x _ => x ∈ J) a p p :=
    (siteTest_iff hp.1.1 hp.1.1 _).mpr (fun c hc _ => hp.2 c hc)
  have hl := loose_of_across hp.1.1
  have hs := replay_relation hl hl hf hf Subset.rfl Subset.rfl ho ht
  refine ⟨u,hu,fun c hc => ?_⟩
  rw [he]
  exact hs.at_layer ((crossing_on hu.1).mp hc).2.1

lemma many_cert_fine {a b v d : ℝ} {k : ℕ} {J : Finset ℤ} {X : AxisZ}
    (hab : a < b) (hx : RegularAxis X) (hm : ManyCrossings v a b d (J : Set ℤ) k X) :
    ∀ᶠ n : ℕ in atTop, GridQuiet a b n X → GridExact a b n J X →
      Cell.Succeeds true (manyCert v a b d k n J) (fun _ => grid a b n J X) := by
  obtain ⟨p,hp,ha⟩ := hm
  let S := ⋃ i, certTimes (p i)
  have hf : S.Finite := Set.finite_iUnion fun i => certTimes_finite (p i)
  have hs (i) : certTimes (p i) ⊆ S := subset_iUnion (fun j => certTimes (p j)) i
  filter_upwards [certGap_fine hf a b,eventually_gt_atTop (0:ℕ)] with n hg hn
  intro hq he
  refine ⟨fun i => pathCert a b n J (p i),⟨?_,?_⟩,fun i => pathCert_accept (hp i).1.1 he⟩
  · intro c i j hi hj
    by_contra hij
    exact pathCert_disjoint hx (hp i).1.1.1 (hp j).1.1.1 (ha hij) hab
      (hg.mono (union_subset (hs i) (hs j))) c hi hj
  · intro i Y hy he' hu
    obtain ⟨f,hf,hd⟩ := place_cert hx (hp i).1.1 (hp i).2 hab hn hq he' hu
    exact replay_box (hp i) hy hab hf ((hg.mono (hs i)).strict hd)

end TetrominoDeposition.Shells.Interior.BarBand
