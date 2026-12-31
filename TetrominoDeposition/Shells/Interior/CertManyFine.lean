/-
Le Chen. Certify all disjoint crossings on each sufficiently fine quiet mesh. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertApart
public import TetrominoDeposition.Shells.Interior.CertPlace
public import TetrominoDeposition.Shells.Interior.CertSites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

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

end TetrominoDeposition.Shells.Interior
