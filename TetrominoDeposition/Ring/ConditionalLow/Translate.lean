/-
Le Chen. Translate the common shortfall to a deterministic time interval. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLow.Target
public import TetrominoDeposition.Ring.ConditionalExit.Band
public import TetrominoDeposition.Cell.RestartClosure
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring.Shortfall

open Graphical Lift Confined

/-- A simultaneous upper bound from the starting interval, with free terminal site. -/
def blocked (s t : Time) (W h : ℝ) (n : Counts) (m : Cell.Bits) : Prop :=
  ∀ (x y q : ℤ) (V : Set ℤ), |(x:ℝ)| ≤ W →
    traceLine n m s (Ioc s t) x y q V → (q:ℝ) ≤ h

lemma blocked_zero (t : Time) (W h : ℝ) (n : Counts) (m : Cell.Bits) :
    blocked 0 t W h n m ↔ ¬ onLine t (exitStarts 0 W,0,0) h n m := by
  rw [Lift.line_iff]
  have starts (x : ℤ) : x ∈ exitStarts 0 W ↔ |(x:ℝ)| ≤ W := by
    rw [Escape.exitStarts_iff,sub_zero]
  constructor
  · rintro hb ⟨x,hx,q,V,hr,hq,_⟩
    obtain ⟨y,path⟩ := lineRecord_iff.mp hr
    exact hq.not_ge (hb x y q V ((starts x).mp hx) path)
  · intro hn x y q V hx path
    exact le_of_not_gt fun hq => hn ⟨x,(starts x).mpr hx,q,V,
      lineRecord_iff.mpr ⟨y,path⟩,hq,x,path.mem,abs_nonneg _⟩

/-- The probe tests a lower threshold, so bounding every successful probe
is equivalent to bounding every attainable integer reward. -/
private def lowRead (l : Time) (W h : ℝ) : Set Cell.Catalogue :=
  {r | ∀ x y q : ℤ, |(x:ℝ)| ≤ W → Cell.probe ⟨(0,l),bot_le⟩ y x q r → (q:ℝ) ≤ h}

private lemma lowRead_meas (l : Time) (W h : ℝ) : MeasurableSet (lowRead l W h) := by
  unfold lowRead
  apply test_forall
  intro x
  apply test_forall
  intro y
  apply test_forall
  intro q
  exact test_imp (test_const (|(x:ℝ)| ≤ W))
    (test_imp (Cell.probe_meas ⟨(0,l),bot_le⟩ y x q) (test_const ((q:ℝ) ≤ h)))

private lemma lowRead_iff {n : Counts} {m : Cell.Bits} {s t l : Time}
    {r : Cell.Catalogue} (hr : good r.1)
    (he : ∀ (x y q : ℤ) (cs : List ℤ),
      Route r.1 r.2 0 x (Ioc 0 l) cs y q ↔ Route n (Cell.marks m) s x (Ioc s t) cs y q)
    (W h : ℝ) : r ∈ lowRead l W h ↔ blocked s t W h n m := by
  constructor
  · rintro hp x y q V hx ⟨cs,path,_⟩
    exact hp x y q hx ((Cell.probe_iff (b := r.2) hr).mpr
      ⟨q,⟨cs,(he x y q cs).mpr path⟩,le_rfl⟩)
  · intro hb x y q hx hp
    obtain ⟨p,⟨cs,path⟩,hle⟩ := (Cell.probe_iff (b := r.2) hr).mp hp
    have hqp : (q : ℝ) ≤ p := Int.cast_le.mpr hle
    exact hqp.trans (hb x y p (seen x (visits x cs)) hx ⟨cs,(he x y p cs).mp path,rfl⟩)

private lemma lowRead_cut {n : Counts} (hn : good n) (m : Cell.Bits)
    {s t : Time} (hst : s ≤ t) (W h : ℝ) :
    Cell.resumeAt s (n,Cell.marks m) ∈ lowRead (t-s) W h ↔ blocked s t W h n m := by
  have hr := Cell.resume_routes hn s (Cell.marks m)
  refine lowRead_iff hr.1 ?_ W h
  intro x y q cs
  simpa only [add_zero,add_tsub_cancel_of_le hst] using
    hr.2 ⟨(0,t-s),bot_le⟩ x cs y q

lemma translated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} {B p : ℝ → ℝ}
    {v δ t₁ D : ℝ} {s t : Time} (hm : MarkedClocks α P N M)
    (hb : Box.lineShortfall P N M v B δ t₁ p) (hD : 1 ≤ D) (hst : s ≤ t)
    (ht : t₁ ≤ (t:ℝ)-s) :
    let l := (t:ℝ)-s
    let b := B l
    p D ≤ P.real {ω | blocked s t (D*b^2) (v*l-δ*b) (N ω) (M ω)} := by
  intro l b
  let X := Cell.recordOf N (Cell.marks ∘ M)
  let F := lowRead (t-s) (D*b^2) (v*l-δ*b)
  have hd := (Cell.cut_inputs (Cell.cell_inputs hm) s).2
  have hg := Cell.search_event (Cell.cell_inputs hm).1
  have he : (Cell.resumeAt s ∘ X) ⁻¹' F =ᵐ[P]
      {ω | blocked s t (D*b^2) (v*l-δ*b) (N ω) (M ω)} :=
    hg.mono fun ω hω => lowRead_cut hω.1 (M ω) hst (D*b^2) (v*l-δ*b)
  have hf : X ⁻¹' F =ᵐ[P]
      {ω | ¬ onLine (t-s) (exitStarts 0 (D*b^2),0,0) (v*l-δ*b) (N ω) (M ω)} :=
    hg.mono fun ω hω => (lowRead_iff (r := X ω) (n := N ω) (m := M ω)
      (s := 0) (t := t-s) (l := t-s) hω.1 (fun _ _ _ _ => Iff.rfl) (D*b^2) (v*l-δ*b)).trans
        (blocked_zero _ _ _ _ _)
  have eq : P ((Cell.resumeAt s ∘ X) ⁻¹' F) = P (X ⁻¹' F) :=
    hd.measure_mem_eq (lowRead_meas _ _ _)
  rw [← measureReal_congr he,measureReal_def,eq,← measureReal_def,measureReal_congr hf]
  have hl : t₁ ≤ ((t-s : Time) : ℝ) := by rwa [NNReal.coe_sub hst]
  have hb' := hb D hD (t-s) hl
  dsimp only at hb'
  rw [NNReal.coe_sub hst] at hb'
  exact hb'

end TetrominoDeposition.Ring.Shortfall
