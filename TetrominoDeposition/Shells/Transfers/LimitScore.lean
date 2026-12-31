/-
Le Chen. Closed threshold for ordinary segment scores. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Transfers.LimitTimes

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Interior

/-- A finite union of translates of the integers has a gap immediately
below any prescribed score. Include zero when choosing the lower cut. -/
private lemma limit_gap {S : Set ℝ} (hS : S.Finite) {x : ℝ} (hx : 0 < x) :
    ∃ z : ℝ, 0 < z ∧ z < x ∧
      ∀ c ∈ S, ∀ m : ℤ, z ≤ (m : ℝ)-c → x ≤ (m : ℝ)-c := by
  let f := fun c : ℝ => ((⌈x+c⌉ - 1 : ℤ) : ℝ) - c
  have hf (c : ℝ) : f c < x :=
    sub_lt_iff_lt_add.mpr (Int.lt_ceil.mp (by omega : ⌈x+c⌉ - 1 < ⌈x+c⌉))
  have hs := (hS.image f).insert 0
  obtain ⟨u,hu,hm⟩ := hs.toFinset.exists_max_image id
    ⟨0,hs.mem_toFinset.mpr (mem_insert _ _)⟩
  have h0 : 0 ≤ u := hm 0 (hs.mem_toFinset.mpr (mem_insert _ _))
  have hux : u < x := by
    rcases hs.mem_toFinset.mp hu with he|⟨c,_,rfl⟩
    · exact he.symm ▸ hx
    · exact hf c
  obtain ⟨z,hz,hzx⟩ := exists_between hux
  refine ⟨z,h0.trans_lt hz,hzx,fun c hc m h => le_of_not_gt fun hlt => ?_⟩
  have hm' : m < ⌈x+c⌉ := Int.lt_ceil.mpr (sub_lt_iff_lt_add.mp hlt)
  have hm'' : m ≤ ⌈x+c⌉ - 1 := by omega
  have he : (m : ℝ)-c ≤ f c := sub_le_sub (Int.cast_le.mpr hm'') le_rfl
  have hu' : f c ≤ u := hm _ (hs.mem_toFinset.mpr (.inr ⟨c,hc,rfl⟩))
  exact hz.not_ge (h.trans (he.trans hu'))

lemma success_closed {v a b r x y : ℝ} {X : AxisZ} (hv : 0 ≤ v)
    (hx : 0 < x) (hX : RegularAxis X)
    (h : ∀ z : ℝ, 0 < z → z < x → ∃ p, Success v a b r z y X p) :
    ∃ p, Success v a b r x y X p := by
  obtain ⟨S,hS,hc⟩ := limit_durations hX v a b r y
  obtain ⟨z,hz,hzx,hg⟩ := limit_gap hS hx
  obtain ⟨p,hp⟩ := h z hz hzx
  obtain ⟨q,hq,ht,_⟩ := trim_success hv hz hp
  have hd := hc hq ht
  obtain ⟨hvalid,ha,hb,hw,hs⟩ := hq
  exact ⟨q,hvalid,ha,hb,hw,hg _ hd q.reward hs⟩

end TetrominoDeposition.Shells.Transfers
