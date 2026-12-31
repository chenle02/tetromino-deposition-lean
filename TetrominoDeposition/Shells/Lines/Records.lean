/-
Le Chen. A regular record is determined by its launches. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ReadRecord
public import TetrominoDeposition.Shells.Diameter.ReadOccurrence

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Graphical (Counts Time regular ring)

/-- Two regular counts with the same ring times are equal. -/
theorem counts_ext {n m : Counts} (hn : regular n) (hm : regular m)
    (h : ∀ i t, ring n i t ↔ ring m i t) : n = m := by
  funext i
  by_contra hne
  obtain ⟨t₁,ht₁⟩ := Function.ne_iff.mp hne
  let A : Set Time := {t | n i t ≠ m i t}
  have hA : A.Nonempty := ⟨t₁,ht₁⟩
  let a := sInf A
  obtain ⟨hn₀,hnm,hnc,-,hnj⟩ := hn i
  obtain ⟨hm₀,hmm,hmc,-,hmj⟩ := hm i
  have hlt : ∀ t < a, n i t = m i t := fun t ht => by
    by_contra hh
    exact absurd (csInf_le (OrderBot.bddBelow A) hh) (not_le.mpr ht)
  by_cases ha : n i a = m i a
  · have h₁ := (hnc.isRightContinuous a).eventually (IsOpen.mem_nhds (isOpen_discrete {n i a}) rfl)
    have h₂ := (hmc.isRightContinuous a).eventually (IsOpen.mem_nhds (isOpen_discrete {m i a}) rfl)
    obtain ⟨b,hb,hab⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one a)).mp (h₁.and h₂)
    obtain ⟨t,ht,htb⟩ := (csInf_lt_iff (OrderBot.bddBelow A) hA).mp (show sInf A < b from hb)
    rcases (csInf_le (OrderBot.bddBelow A) ht).eq_or_lt with he | hl
    · exact ht (he ▸ ha)
    · obtain ⟨h₃,h₄⟩ := hab ⟨hl,htb⟩
      exact ht ((show n i t = n i a from h₃).trans (ha.trans (show m i t = m i a from h₄).symm))
  · have h₀ : 0 < a := by
      refine pos_iff_ne_zero.mpr fun h₀ => ha ?_
      rw [h₀,hn₀,hm₀]
    have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,h₀⟩
    have hl : leftLim (n i) a = leftLim (m i) a := by
      refine tendsto_nhds_unique (hnm.tendsto_leftLim a) ?_
      refine (hmm.tendsto_leftLim a).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hlt t ht).symm
    by_cases hr : ring n i a
    · exact ha (by rw [(hnj a hr).1,(hmj a ((h i a).mp hr)).1,hl])
    · have h₁ := le_antisymm (not_lt.mp fun hh => hr ⟨h₀,hh⟩) (hnm.leftLim_le le_rfl)
      have h₂ := le_antisymm (not_lt.mp fun hh => (mt (h i a).mpr hr) ⟨h₀,hh⟩)
        (hmm.leftLim_le le_rfl)
      exact ha (h₁.trans (hl.trans h₂.symm))

theorem launch_ext {X Y : AxisZ} (hX : RegularAxis X) (hY : RegularAxis Y)
    (h : ∀ t z, Launch X t z ↔ Launch Y t z) : X = Y := by
  have hs (s e : Bool) : Diameter.streams s e X = Diameter.streams s e Y := by
    refine counts_ext (Diameter.streams_regular hX s e) (Diameter.streams_regular hY s e)
      fun i u => ?_
    rcases eq_or_ne u 0 with rfl | hu
    · exact ⟨fun k => (lt_irrefl _ k.1).elim,fun k => (lt_irrefl _ k.1).elim⟩
    have hp : (0:ℝ) < u := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
    cases s
    · have hh := h (-(u:ℝ)) (i,e)
      simp [Launch,not_lt.mpr (neg_nonpos.mpr hp.le)] at hh
      exact hh
    · have hh := h (u:ℝ) (i,e)
      simp [Launch,hp] at hh
      exact hh
  rw [← Insertion.read_store hX,← Insertion.read_store hY]
  congr 1
  refine Prod.ext (funext fun z => funext fun t => ?_) (funext fun z => funext fun t => ?_)
  · exact congrFun (congrFun (hs true z.2) z.1) t
  · exact congrFun (congrFun (hs false z.2) z.1) t

end TetrominoDeposition.Shells.Lines
