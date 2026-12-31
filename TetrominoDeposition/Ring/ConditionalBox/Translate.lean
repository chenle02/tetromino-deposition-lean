/-
Le Chen. Translate the whole-duration displacement penalty by a deterministic cut. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.Target
public import TetrominoDeposition.Cell.RestartClosure
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring.Box

open Graphical

/-- A probe from physical input y to output x tests for some reward
at least q. A larger reward still violates the same upper bound. -/
private def penaltyTest (l : Time) (v b z u : ℝ) : Set Cell.Catalogue :=
  {r | ∃ x y q : ℤ, |(x : ℝ) - z| ≤ b^2 ∧
    (¬ bound v (1/(2*b)) (u*b) 0 l x y q) ∧ Cell.probe ⟨(0,l),bot_le⟩ y x q r}

private lemma penaltyTest_meas (l : Time) (v b z u : ℝ) :
    MeasurableSet (penaltyTest l v b z u) := by
  unfold penaltyTest
  apply test_exists
  intro x
  apply test_exists
  intro y
  apply test_exists
  intro q
  exact (test_const _).inter ((test_const _).inter (Cell.probe_meas _ _ _ _))

private def violation (s t : Time) (v b z u : ℝ) : Set Cell.Catalogue :=
  {r | ∃ (x y q : ℤ) (cs : List ℤ), |(x : ℝ) - z| ≤ b^2 ∧
    Route r.1 r.2 s x (Ioc s t) cs y q ∧ ¬ bound v (1/(2*b)) (u*b) s t x y q}

private lemma penaltyTest_iff {n : Counts} (hn : good n) (m : Marks)
    (l : Time) (v b z u : ℝ) :
    (n,m) ∈ penaltyTest l v b z u ↔ (n,m) ∈ violation 0 l v b z u := by
  constructor
  · rintro ⟨x,y,q,hx,hq,hp⟩
    obtain ⟨p,⟨cs,hr⟩,hle⟩ := (Cell.probe_iff hn).mp hp
    refine ⟨x,y,p,cs,hx,hr,fun h => hq ?_⟩
    have hqp : (q : ℝ) ≤ p := Int.cast_le.mpr hle
    exact le_trans (sub_le_sub hqp le_rfl) h
  · rintro ⟨x,y,q,cs,hx,hr,hq⟩
    exact ⟨x,y,q,hx,hq,(Cell.probe_iff hn).mpr ⟨q,⟨cs,hr⟩,le_rfl⟩⟩

private lemma penaltyTest_cut {n : Counts} (hn : good n) (m : Marks)
    {s t : Time} (hst : s ≤ t) (v b z u : ℝ) :
    Cell.resumeAt s (n,m) ∈ penaltyTest (t-s) v b z u ↔
      (n,m) ∈ violation s t v b z u := by
  have hr := Cell.resume_routes hn s m
  let r := Cell.resumeAt s (n,m)
  have eq (x y q : ℤ) (cs : List ℤ) :
      Route r.1 r.2 0 x (Ioc 0 (t-s)) cs y q ↔ Route n m s x (Ioc s t) cs y q := by
    simpa only [add_zero,add_tsub_cancel_of_le hst] using
      hr.2 ⟨(0,t-s),bot_le⟩ x cs y q
  have he : r ∈ penaltyTest (t-s) v b z u ↔ r ∈ violation 0 (t-s) v b z u :=
    penaltyTest_iff hr.1 r.2 _ _ _ _ _
  apply he.trans
  simp only [violation,mem_ofPred_eq,eq,bound,NNReal.coe_sub hst,NNReal.coe_zero,sub_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {v : ℝ} {B : ℝ → ℝ}
  {t₀ A c : ℝ}

lemma translated_penalty (hm : MarkedClocks α P N M) (hp : fullPenalty P N M v B t₀ A c)
    {s t : Time} (hst : s ≤ t) (ht : t₀ ≤ (t : ℝ) - s) (z u : ℝ) (hu : 1 ≤ u) :
    let b := B ((t : ℝ) - s)
    P.real {ω | ∃ (x y q : ℤ) (cs : List ℤ), |(x : ℝ) - z| ≤ b^2 ∧
      Route (N ω) (Cell.marks (M ω)) s x (Ioc s t) cs y q ∧
      ¬ bound v (1/(2*b)) (u*b) s t x y q} ≤ A * Real.exp (-(c*u)) := by
  intro b
  let X := Cell.recordOf N (Cell.marks ∘ M)
  let D := penaltyTest (t-s) v b z u
  have hd := (Cell.cut_inputs (Cell.cell_inputs hm) s).2
  have hg := Cell.search_event (Cell.cell_inputs hm).1
  have he : (Cell.resumeAt s ∘ X) ⁻¹' D =ᵐ[P] X ⁻¹' violation s t v b z u :=
    hg.mono fun ω h => (penaltyTest_cut h.1 (Cell.marks (M ω)) hst v b z u)
  have hf : X ⁻¹' D =ᵐ[P] X ⁻¹' violation 0 (t-s) v b z u :=
    hg.mono fun ω h => (penaltyTest_iff h.1 (Cell.marks (M ω)) (t-s) v b z u)
  have eq : P ((Cell.resumeAt s ∘ X) ⁻¹' D) = P (X ⁻¹' D) :=
    hd.measure_mem_eq (penaltyTest_meas _ _ _ _ _)
  change P.real (X ⁻¹' violation s t v b z u) ≤ _
  rw [← measureReal_congr he,measureReal_def,eq,← measureReal_def,measureReal_congr hf]
  have hl : t₀ ≤ ((t-s : Time) : ℝ) := by rwa [NNReal.coe_sub hst]
  have h := hp (t-s) hl z u hu
  dsimp only at h
  rw [NNReal.coe_sub hst] at h
  exact h

end TetrominoDeposition.Ring.Box
