/-
Le Chen. Paths in the changed clocks, cut at the added launches they use. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Lines.Reach
public import TetrominoDeposition.Shells.Variables.Instant
public import TetrominoDeposition.Shells.Diameter.SpliceSum
public import TetrominoDeposition.Shells.Selected.TraceQuiet

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (splice_before_lt_after splice_restrict splice_cost splice_persist)

variable {X Y : AxisZ} {N : Set (ℝ × Tag)} {p : History} {c d : Layer}

/-- Y has the launches of X and the finitely many launches N at new times. -/
structure More (X Y : AxisZ) (N : Set (ℝ × Tag)) : Prop where
  finite : N.Finite
  new : ∀ t z, Launch Y t z ↔ Launch X t z ∨ (t,z) ∈ N
  regular : RegularAxis Y

/-- The path is at the site of the added launch q when q comes. -/
def Hit (N : Set (ℝ × Tag)) (p : History) (q : ℝ × Tag) : Prop :=
  q ∈ N ∧ p.first ≤ before q.1 ∧ after q.1 ≤ p.last ∧ p.site (before q.1) = q.2.1

/-- No added launch is used from the layer c to the layer d. -/
def Unused (N : Set (ℝ × Tag)) (p : History) (c d : Layer) : Prop :=
  ∀ q ∈ N, c ≤ before q.1 → after q.1 ≤ d → p.site (before q.1) ≠ q.2.1

/-- Two used launches with the same time are one. -/
theorem More.eq_of_time (h : More X Y N) {q q' : ℝ × Tag} (hq : q ∈ N) (hq' : q' ∈ N)
    (ht : q.1 = q'.1) : q = q' := by
  refine Prod.ext ht (Selected.launch_unique h.regular (s := q.1) ((h.new _ _).mpr (.inr hq)) ?_)
  rw [ht]
  exact (h.new _ _).mpr (.inr hq')

theorem after_le_before {t u : ℝ} (h : t < u) : after t ≤ before u :=
  Prod.Lex.le_iff.mpr (.inl h)

theorem lt_of_after_le {t u : ℝ} (h : after t ≤ before u) : t < u := by
  refine lt_of_le_of_ne (Interior.time_mono h) fun he => ?_
  subst he
  exact (splice_before_lt_after t).not_ge h

/-- A part without added launches is a path of the old clocks. -/
theorem More.old (h : More X Y N) (cut : Cutting Y) (hp : p.Valid Y none)
    (hc : IsLayer none c) (hd : IsLayer none d) (hw : p.Within c d) (hu : Unused N p c d) :
    (p.restrict c d).Across X none c d := by
  obtain ⟨hr,hs⟩ := cut.1 p none hp c d hc hd hw
  refine splice_persist hr fun t h₁ h₂ e => ?_
  have hm : before t ∈ Icc c d := ⟨h₁,(splice_before_lt_after t).le.trans h₂⟩
  rw [hs _ hm,h.new]
  exact or_iff_left fun hn => hu _ hn h₁ h₂ rfl

/-- The last used launch before the layer d, if there is one from the layer c on. -/
theorem More.last_hit (h : More X Y N) (p : History) (c d : Layer) :
    Unused N p c d ∨ ∃ q ∈ N, c ≤ before q.1 ∧ after q.1 ≤ d ∧ p.site (before q.1) = q.2.1 ∧
      Unused N p (after q.1) d := by
  classical
  let F := h.finite.toFinset.filter fun q => c ≤ before q.1 ∧ after q.1 ≤ d ∧
    p.site (before q.1) = q.2.1
  rcases F.eq_empty_or_nonempty with he | hne
  · refine .inl fun q hq h₁ h₂ h₃ => ?_
    have : q ∈ F := Finset.mem_filter.mpr ⟨h.finite.mem_toFinset.mpr hq,h₁,h₂,h₃⟩
    rw [he] at this
    exact Finset.notMem_empty _ this
  · obtain ⟨q,hq,hm⟩ := F.exists_max_image Prod.fst hne
    obtain ⟨hn,h₁,h₂,h₃⟩ := Finset.mem_filter.mp hq
    refine .inr ⟨q,h.finite.mem_toFinset.mp hn,h₁,h₂,h₃,fun q' hq' h₄ h₅ h₆ => ?_⟩
    have ht := lt_of_after_le h₄
    have := hm q' (Finset.mem_filter.mpr ⟨h.finite.mem_toFinset.mpr hq',
      h₁.trans ((splice_before_lt_after _).le.trans h₄),h₅,h₆⟩)
    exact ht.not_ge this

/-- The first used launch from the layer c on, if there is one before the layer d. -/
theorem More.first_hit (h : More X Y N) (p : History) (c d : Layer) :
    Unused N p c d ∨ ∃ q ∈ N, c ≤ before q.1 ∧ after q.1 ≤ d ∧ p.site (before q.1) = q.2.1 ∧
      Unused N p c (before q.1) := by
  classical
  let F := h.finite.toFinset.filter fun q => c ≤ before q.1 ∧ after q.1 ≤ d ∧
    p.site (before q.1) = q.2.1
  rcases F.eq_empty_or_nonempty with he | hne
  · refine .inl fun q hq h₁ h₂ h₃ => ?_
    have : q ∈ F := Finset.mem_filter.mpr ⟨h.finite.mem_toFinset.mpr hq,h₁,h₂,h₃⟩
    rw [he] at this
    exact Finset.notMem_empty _ this
  · obtain ⟨q,hq,hm⟩ := F.exists_min_image Prod.fst hne
    obtain ⟨hn,h₁,h₂,h₃⟩ := Finset.mem_filter.mp hq
    refine .inr ⟨q,h.finite.mem_toFinset.mp hn,h₁,h₂,h₃,fun q' hq' h₄ h₅ h₆ => ?_⟩
    have ht := lt_of_after_le h₅
    have := hm q' (Finset.mem_filter.mpr ⟨h.finite.mem_toFinset.mpr hq',
      h₄,h₅.trans ((splice_before_lt_after _).le.trans h₂),h₆⟩)
    exact ht.not_ge this

end TetrominoDeposition.Shells.Lines
