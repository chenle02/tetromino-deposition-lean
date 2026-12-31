/-
Le Chen. Removing spatial truncation and approximating arbitrary endpoint times. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.TailCandidate
public import TetrominoDeposition.Shells.Interior.CertFinite
public import TetrominoDeposition.Shells.Free.WordApprox

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Free

open MeasureTheory
open scoped ENNReal

open Cell (AxisZ)
open Variables (Scales)

namespace Tail

variable {S : Scales} {v rate a s : ℝ} {z i j : ℤ} {X : AxisZ} {t : ℝ≥0∞}

def box (n : ℕ) : Set ℤ := Icc (-(n:ℤ)) (n:ℤ)

lemma box_finite (n : ℕ) : (box n).Finite := finite_Icc _ _

lemma box_mono : Monotone box := by
  intro m n h
  exact Icc_subset_Icc (neg_le_neg (Int.ofNat_le.mpr h)) (Int.ofNat_le.mpr h)

lemma in_box (p : History) : ∃ n, p.Confined none (box n) := by
  obtain ⟨n,hn⟩ := ((Interior.cert_sites_finite p).image Int.natAbs).exists_le
  refine ⟨n,fun c _ => ?_⟩
  have h := hn (p.site c).natAbs ⟨_,⟨c,rfl⟩,rfl⟩
  show -(n:ℤ) ≤ p.site c ∧ p.site c ≤ (n:ℤ)
  omega

lemma exhaust (hx : RegularAxis X) :
    t < clipped S v rate a s z i j univ X ↔
    ∃ n, t < clipped S v rate a s z i j (box n) X := by
  constructor
  · intro ht
    obtain ⟨p,hp,_,hw⟩ := (clipped_iff hx).mp ht
    obtain ⟨n,hJ⟩ := in_box p
    exact ⟨n,(clipped_iff hx).mpr ⟨p,hp,hJ,hw⟩⟩
  · rintro ⟨n,hn⟩
    exact lt_clipped_mono (subset_univ _) hn

lemma clipped_value (hx : RegularAxis X) (hc : Cutting X) (hv : 0 ≤ v)
    (hr : 0 < rate) (hs : 0 < s) (hb : 0 < S.B s) (a : ℝ) (z i j : ℤ) :
    clipped S v rate a s z i j univ X = value S v rate a s z i j X := by
  apply le_antisymm <;> apply le_of_not_gt <;> intro ht
  · obtain ⟨p,hp,_,hw⟩ := (clipped_iff hx).mp ht
    apply lt_irrefl (value S v rate a s z i j X)
    exact lt_iSup_iff.mpr ⟨p,lt_iSup_iff.mpr ⟨hp.1,hw⟩⟩
  · obtain ⟨p,hp,hw⟩ := candidate_approx hx hc hv hr hs hb ht
    exact lt_irrefl _ ((clipped_iff hx).mpr ⟨p,hp,fun _ _ => mem_univ _,hw⟩)

end Tail

end TetrominoDeposition.Shells.Free
