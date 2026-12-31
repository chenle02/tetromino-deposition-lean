/-
Le Chen. Removing a segment of added decisions leaves old paths. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ExcStep

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

open Interior (certTimes certTimes_finite)

variable {X Y : AxisZ} {p : History} {t u b y W : ℝ} {a c : Layer}

def extra (X Y : AxisZ) (p : History) : Set ℝ :=
  {s | p.first ≤ before s ∧ after s ≤ p.last ∧
    ∃ e, Launch Y s (p.site (before s),e) ∧ ¬ Launch X s (p.site (before s),e)}

lemma extra_finite (hp : p.Valid Y none) (X : AxisZ) : (extra X Y p).Finite := by
  refine (certTimes_finite p).subset ?_
  rintro s ⟨ha,hb,e,hl,_⟩
  obtain ⟨d,hd,he,_⟩ := hp.2.2.2.2.2 _ _ _ ha hb
    (Diameter.splice_required.mpr ⟨s,e,hl,rfl,rfl,rfl⟩)
  exact ⟨d,hd,congrArg time he⟩

lemma old_of_empty (hm : ∀ t z, Launch X t z → Launch Y t z)
    (hp : p.Valid Y none) (he : ¬ (extra X Y p).Nonempty) : p.Valid X none := by
  have ha : p.Across Y none p.first p.last := ⟨hp,rfl,rfl⟩
  refine (Diameter.splice_persist (Y := X) ha ?_).1
  intro s hl hr e
  exact ⟨fun h => Classical.byContradiction fun hn => he ⟨s,hl,hr,e,h,hn⟩,hm _ _⟩

lemma old_cut (hy : Cutting Y) (hm : ∀ t z, Launch X t z → Launch Y t z)
    (hp : p.Valid Y none) (ha : IsLayer none a) (hc : IsLayer none c)
    (hw : p.Within a c)
    (he : ∀ s ∈ extra X Y p, a ≤ before s → after s ≤ c → False) :
    (p.restrict a c).Valid X none := by
  obtain ⟨hq,hs⟩ := hy.1 p none hp a c ha hc hw
  refine (Diameter.splice_persist (Y := X) hq ?_).1
  intro s hl hr e
  rw [hs _ ⟨hl,(splice_before_lt_after s).le.trans hr⟩]
  refine ⟨fun h => ?_,hm _ _⟩
  by_contra hn
  exact he s ⟨hw.1.trans hl,hr.trans hw.2.2,e,h,hn⟩ hl hr

lemma added_sites (hy : Cutting Y)
    (hn : ∀ t z, Launch Y t z → ¬ Launch X t z →
      t ∈ Ioo u (u+b) ∧ z.1 ∈ siteWindow y W)
    (hp : p.Valid Y none) (ht : t ∈ extra X Y p) :
    t ∈ Ioo u (u+b) ∧ p.site (before t) ∈ siteWindow y (W+1) ∧
      p.site (after t) ∈ siteWindow y (W+1) := by
  obtain ⟨hl,hr,e,h,h'⟩ := ht
  obtain ⟨hs,hi⟩ := hn _ _ h h'
  refine ⟨hs,?_,step_window hi (step hy hp hl hr)⟩
  change |(p.site (before t) : ℝ)-y| ≤ W at hi
  exact hi.trans (le_add_of_nonneg_right zero_le_one)

end Exc

end TetrominoDeposition.Shells.Count
