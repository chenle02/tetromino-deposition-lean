/-
Le Chen. The two facts about the clocks that the bridge needs: no launch at a grid time,
almost surely, and below any time a gap with no launch of a given column. With them a path on
a real subinterval is one route inside the rounded window. Book, Chapter 15 ("almost surely no
launch is at an integer time").
-/
module

public import TetrominoDeposition.Cell.PowerReturnBridge
public import TetrominoDeposition.Cell.PowerReturnGrid
public import TetrominoDeposition.Cell.QuietCut
public import TetrominoDeposition.Cell.Rule

@[expose] public section
noncomputable section

open Function Set MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Return

open DisjCert

open scoped Classical

variable {n : Counts} {M : Bits} {s₀ σ τ : Time}

/-- For the one-cell rule a launch covers only its own site. -/
lemma cover_ring {x : ℤ} {u : Time} (h : cover n (marks M) x u) : ring n x u := by
  obtain ⟨a,g,⟨hr,hg⟩,hx⟩ := h
  have hf : footprint (cell (M (a,leftLim (n a) u))) = {0} := (cell_data _).1
  have hx' : x - a ∈ footprint (cell (M (a,leftLim (n a) u))) := by
    rw [← hg] at hx; exact hx
  rw [hf] at hx'
  have e : x = a := by simpa [sub_eq_zero] using hx'
  rw [e]; exact hr

/-- Below any time there is a gap with no launch covering a given site. -/
lemma gap_exists (hn : regular n) {c : Time} (hc : c < σ) (x : ℤ) :
    ∃ s', c ≤ s' ∧ s' < σ ∧ ∀ u ∈ Ioo s' σ, ¬ cover n (marks M) x u := by
  have hfin := (hn x).2.2.2.1 σ
  let G : Finset Time := insert c (hfin.toFinset.filter fun u => u < σ)
  have hne : G.Nonempty := ⟨c,Finset.mem_insert_self _ _⟩
  refine ⟨G.max' hne,Finset.le_max' _ _ (Finset.mem_insert_self _ _),?_,fun u hu hcov => ?_⟩
  · rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hc
    · exact (Finset.mem_filter.1 hy).2
  · have hr := cover_ring hcov
    have hG : u ∈ G := Finset.mem_insert_of_mem
      (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ⟨hu.2.le,hr⟩,hu.2⟩)
    exact absurd (Finset.le_max' _ _ hG) (not_le.2 hu.1)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- Almost surely no launch is at a time of the grid s₀ + j. -/
lemma grid_quiet (h : MarkedClocks α P N B) (s₀ : Time) :
    ∀ᵐ ω ∂P, ∀ (j : ℕ) (z : ℤ), ¬ cover (N ω) (marks (B ω)) z (s₀ + (j : Time)) := by
  have hq : ∀ᵐ ω ∂P, ∀ (j : ℕ) (a : ℤ), ¬ ring (N ω) a (s₀ + (j : Time)) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun a => quiet_at h.1 a _
  filter_upwards [hq] with ω hω j z hc
  exact hω j z (cover_ring hc)

/-- A path on a real subinterval [σ, τ] of the slab, with its used launches,
is one route with the same used launches and reward inside the rounded window,
on regular clocks with no launch at a grid time. -/
theorem uses_rounded (hn : regular n)
    (hq : ∀ (j : ℕ) (z : ℤ), ¬ cover n (marks M) z (s₀ + (j : Time))) (hs : s₀ ≤ σ)
    (hστ : σ ≤ τ) {w : Set Time} (hw : w ⊆ Icc σ τ) {y x q : ℤ} {S : Finset Key}
    (h : Uses n M σ w y x q S) :
    ∃ (s' : Time) (w' : Set Time) (cs : List ℤ), s₀ + (gridLo s₀ σ : Time) ≤ s' ∧
      w' ⊆ Ioc (s₀ + (gridLo s₀ σ : Time)) (s₀ + (gridHi s₀ τ : Time)) ∧
      UsedKeys n (marks M) s' S y w' cs x q := by
  obtain ⟨s',w',cs,h₁,h₂,h₃⟩ := uses_one (gridLo_le hs) hστ hw h
    (fun e z => by rw [← e]; exact hq _ z) (fun hlt => gap_exists hn hlt x)
  exact ⟨s',w',cs,h₁,h₂.trans (Ioc_subset_Ioc_right (le_gridHi τ)),h₃⟩

end Return

end TetrominoDeposition.Cell
