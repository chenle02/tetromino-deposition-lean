/-
Le Chen. A path reads only the launches at its occupied sites. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.Regions

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

variable {X Y : AxisZ} {p : History} {a b : Layer}

lemma splice_required {i : ℤ} {tag : Option Cell.Tag} :
    Required X none i a b tag ↔
      ∃ t e, Launch X t (i,e) ∧ a = before t ∧ b = after t ∧ tag = some (i,e) := by
  simp [Required]

lemma splice_persist (hp : p.Across X none a b)
    (he : ∀ t, a ≤ before t → after t ≤ b → ∀ e,
      Launch X t (p.site (before t),e) ↔ Launch Y t (p.site (before t),e)) :
    p.Across Y none a b := by
  obtain ⟨⟨hf,hl,ho,hs,hstep,hall⟩,rfl,rfl⟩ := hp
  refine ⟨⟨hf,hl,ho,hs,?_,?_⟩,rfl,rfl⟩
  · intro d hd
    obtain ⟨ha,hb,c,hc,hr⟩ := hstep d hd
    obtain ⟨t,e,ht,rfl,hpost,htag⟩ := splice_required.mp hr
    refine ⟨ha,hb,_,hc,splice_required.mpr ⟨t,e,?_,rfl,hpost,htag⟩⟩
    exact (he t hc (hpost.symm.trans_le hb) e).mp ht
  · intro c d tag hc hd hr
    obtain ⟨t,e,ht,rfl,rfl,rfl⟩ := splice_required.mp hr
    exact hall _ _ _ hc hd (splice_required.mpr ⟨t,e,(he t hc hd e).mpr ht,rfl,rfl,rfl⟩)

lemma splice_avoid (hp : p.Across X none a b) (D : Region)
    (he : ∀ t, a ≤ before t → after t ≤ b → ∀ z : Cell.Tag,
      ¬ (t ∈ Icc D.lo D.hi ∧ z.1 ∈ D.sites) → (Launch X t z ↔ Launch Y t z))
    (hav : ∀ t ∈ Icc D.lo D.hi, a ≤ before t → after t ≤ b →
      p.site (before t) ∉ D.sites) : p.Across Y none a b := by
  refine splice_persist hp fun t h₁ h₂ e => he t h₁ h₂ _ ?_
  exact fun h => hav t h.1 h₁ h₂ h.2

lemma splice_unaffected {t : ℝ} {z : Cell.Tag}
    (hnew : ∀ s u, Launch Y s u ↔ Launch X s u ∨ (s = t ∧ u = z))
    (hp : p.Across X none a b)
    (h : a ≤ before t → after t ≤ b → p.site (before t) ≠ z.1) :
    p.Across Y none a b := by
  refine splice_persist hp fun s ha hb e => ?_
  rw [hnew]
  exact ⟨Or.inl,fun hs => hs.resolve_right (by
    rintro ⟨rfl,he⟩
    exact h ha hb (congrArg Prod.fst he))⟩

end TetrominoDeposition.Shells.Diameter
