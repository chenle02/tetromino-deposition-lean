/-
Le Chen. Translate simultaneous unconstrained connections by a deterministic cut. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalJoin.Target
public import TetrominoDeposition.Cell.RestartClosure
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring.Connections

open Graphical Confined

/-- The physical input of the probe is the last site of the backward route. -/
private def joinRead (l : Time) (I : Set ℤ) (h : ℝ) : Set Cell.Catalogue :=
  {r | ∀ x ∈ I, ∀ y ∈ I, Cell.probe ⟨(0,l),bot_le⟩ y x ⌈h⌉ r}

private lemma joinRead_meas (l : Time) (I : Set ℤ) (h : ℝ) :
    MeasurableSet (joinRead l I h) := by
  unfold joinRead
  apply test_forall
  intro x
  refine test_imp (test_const (x ∈ I)) ?_
  apply test_forall
  intro y
  exact test_imp (test_const (y ∈ I)) (Cell.probe_meas ⟨(0,l),bot_le⟩ y x ⌈h⌉)

private lemma joinRead_iff {n : Counts} {m : Cell.Bits} {s t l : Time}
    {r : Cell.Catalogue} (hr : good r.1)
    (he : ∀ (x y q : ℤ) (cs : List ℤ),
      Route r.1 r.2 0 x (Ioc 0 l) cs y q ↔ Route n (Cell.marks m) s x (Ioc s t) cs y q)
    (I : Set ℤ) (h : ℝ) :
    r ∈ joinRead l I h ↔ joins I univ h (traceLine n m s (Ioc s t)) := by
  constructor
  · intro hp x hx y hy
    obtain ⟨q,⟨cs,hq⟩,hle⟩ := (Cell.probe_iff (b := r.2) hr).mp (hp x hx y hy)
    exact ⟨q,_,subset_univ _,Int.ceil_le.mp hle,cs,(he x y q cs).mp hq,rfl⟩
  · intro hj x hx y hy
    obtain ⟨q,_,_,hle,cs,hq,_⟩ := hj x hx y hy
    exact (Cell.probe_iff (b := r.2) hr).mpr
      ⟨q,⟨cs,(he x y q cs).mpr hq⟩,Int.ceil_le.mpr hle⟩

private lemma joinRead_cut {n : Counts} (hn : good n) (m : Cell.Bits)
    {s t : Time} (hst : s ≤ t) (I : Set ℤ) (h : ℝ) :
    Cell.resumeAt s (n,Cell.marks m) ∈ joinRead (t-s) I h ↔
      joins I univ h (traceLine n m s (Ioc s t)) := by
  have hr := Cell.resume_routes hn s (Cell.marks m)
  refine joinRead_iff hr.1 ?_ I h
  intro x y q cs
  simpa only [add_zero,add_tsub_cancel_of_le hst] using
    hr.2 ⟨(0,t-s),bot_le⟩ x cs y q

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {v : ℝ} {B : ℝ → ℝ}
  {D C p : ℝ}

lemma translated_join (hm : MarkedClocks α P N M) (hj : Box.fullJoin P N M v B D C p)
    {s t : Time} (hst : s ≤ t) (z u : ℝ) (hu : 1 ≤ u) (ht : C*u^p ≤ (t:ℝ)-s) :
    let T := (t:ℝ)-s
    let b := B T
    let I := {x : ℤ | |(x:ℝ)-z| ≤ D*b^2}
    let h := v*T - C*b*u^p
    P.real {ω | ¬ joins I univ h (traceLine (N ω) (M ω) s (Ioc s t))} ≤
      C * Real.exp (-u) := by
  intro T b I h
  let X := Cell.recordOf N (Cell.marks ∘ M)
  let F := (joinRead (t-s) I h)ᶜ
  have hd := (Cell.cut_inputs (Cell.cell_inputs hm) s).2
  have hg := Cell.search_event (Cell.cell_inputs hm).1
  have he : (Cell.resumeAt s ∘ X) ⁻¹' F =ᵐ[P]
      {ω | ¬ joins I univ h (traceLine (N ω) (M ω) s (Ioc s t))} :=
    hg.mono fun ω hω => not_congr (joinRead_cut hω.1 (M ω) hst I h)
  have hf : X ⁻¹' F =ᵐ[P]
      {ω | ¬ joins I univ h (traceLine (N ω) (M ω) 0 (Ioc 0 (t-s)))} :=
    hg.mono fun ω hω => not_congr (joinRead_iff (r := X ω) (n := N ω) (m := M ω)
      (s := 0) (t := t-s) (l := t-s) hω.1 (fun _ _ _ _ => Iff.rfl) I h)
  have eq : P ((Cell.resumeAt s ∘ X) ⁻¹' F) = P (X ⁻¹' F) :=
    hd.measure_mem_eq (joinRead_meas _ _ _).compl
  rw [← measureReal_congr he,measureReal_def,eq,← measureReal_def,measureReal_congr hf]
  have hl : C*u^p ≤ ((t-s : Time) : ℝ) := by rwa [NNReal.coe_sub hst]
  have hj' := hj (t-s) z u hu hl
  dsimp only at hj'
  rw [NNReal.coe_sub hst] at hj'
  exact hj'

end TetrominoDeposition.Ring.Connections
