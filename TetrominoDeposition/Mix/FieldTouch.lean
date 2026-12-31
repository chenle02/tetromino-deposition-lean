/-
Le Chen. Contact at a given change of colour as a measurable event
of the field of the marked clocks. The reading through path scores holds for the field and for a
field with one box redrawn.
-/
module

public import TetrominoDeposition.Mix.BoxRedrawPair
public import TetrominoDeposition.Mix.TouchPaths
public import TetrominoDeposition.Cell.SlabRedrawReal
public import TetrominoDeposition.Cell.ContactSplit

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField Bits marks clocksOf fieldOf)
open Cell.Redraw (prefixAt)
open Cell.IncrementSupply (Contact cut)
open Cell.BoxRedraw

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T r a b : Time} {m : ℕ} {k p : ℤ}
  {h : ℝ}

/-- The fields with the change of colour k at the cut r and a contact with the allowance h. -/
def touchField (T r : Time) (m : ℕ) (p k : ℤ) (h : ℝ) : Set ClockField :=
  prefixAt (X.physical r) ⁻¹' Cell.ContactMarks.cutGate (X.physical T) (X.physical r) m p k ∩
    Cell.Competition.countedField (X.physical T) (X.physical r) m p k (h / X.d)

lemma touchField_meas (T r : Time) (m : ℕ) (p k : ℤ) (h : ℝ) :
    MeasurableSet (touchField X T r m p k h) :=
  (Cell.restart_meas (fun _ => X.physical r)
    (Cell.ContactMarks.cutGate_meas _ _ _ _ _)).inter
    (Cell.Competition.countedField_meas _ _ _ _ _ _)

/-- On good clocks. -/
lemma touchField_iff (hr : r ≤ T) (hm : 1 ≤ m) {n : Counts} (hn : good n) (B : Bits) :
    fieldOf n B ∈ touchField X T r m p k h ↔
      cut n (marks B) (X.physical T) (X.physical r) m p = k ∧
        Contact n (marks B) (X.physical T) (X.physical r) m p (h / X.d) := by
  have hy : (1:ℤ) ≤ m := by exact_mod_cast hm
  have hrt := phys_mono X hr
  refine (and_congr (Cell.ContactMarks.cutGate_iff hn hrt hy B p k)
    (Cell.Competition.counted_field hn hrt B m hy p k _).symm).trans ?_
  constructor
  · rintro ⟨h1,h2,-⟩
    exact ⟨h1,h2⟩
  · rintro ⟨rfl,h2⟩
    exact ⟨rfl,h2,h2.1⟩

/-- The field reads contact as the paths of the sticky layer do. -/
def FieldReads (x : ClockField) : Prop :=
  ∀ T r : Time, r ≤ T → ∀ m : ℕ, 1 ≤ m → ∀ (p k : ℤ) (h : ℝ),
    x ∈ touchField X T r m p k h ↔
      pathCut X.d (fieldE X x) (fieldS X x) T r m (X.d * p) = k ∧
        PathContact X.d (fieldE X x) (fieldS X x) T r m (X.d * p) h

lemma reads_all : ∀ᵐ ω ∂X.law, FieldReads X (clocksOf X.N X.B ω) := by
  filter_upwards [touchPaths S X, Cell.search_event X.clocks.1] with ω hω hg T r hr m hm p k h
  obtain ⟨e,hc⟩ := hω T r hr m p
  refine (touchField_iff X hr hm hg.1 (X.B ω)).trans ?_
  rw [e]
  exact and_congr_right fun _ => (hc h).1

/-- The redrawn field reads contact in the same way. -/
theorem redraw_reads (hab : a ≤ b) (Z : Set ℤ) : ∀ᵐ w ∂(X.law.prod X.law),
    FieldReads X (boxRedraw X Z a b (clocksOf X.N X.B w.1) (clocksOf X.N X.B w.2)) := by
  have hφ := phys_mono X hab
  obtain ⟨V,hV,hV0,hc⟩ := Cell.field_hull.{v} X.clocks
    (Bad := fun n B => ¬ FieldReads X (fieldOf n B)) (e := 0) (by
      intro Ω' _ P' _ N' B' h'
      exact le_of_eq (ae_iff.1 (reads_all ⟨X.α,X.pos,P',inferInstance,N',B',h'⟩)))
  have m := Cell.clocks_meas X.clocks
  have mX : Measurable fun w : S × S => boxRedraw X Z a b (clocksOf X.N X.B w.1)
      (clocksOf X.N X.B w.2) :=
    (redraw_meas _ _ _).comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd))
  have z : (X.law.prod X.law) ((fun w : S × S => boxRedraw X Z a b (clocksOf X.N X.B w.1)
      (clocksOf X.N X.B w.2)) ⁻¹' V) = 0 := by
    rw [← Measure.map_apply mX hV]
    change (X.law.prod X.law).map (fun w => redraw _ _ _ _ _) V = 0
    rw [redraw_law X.clocks Z hφ, Measure.map_apply m hV]
    exact le_antisymm hV0 zero_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z, Cell.Slab.redraw_real X.clocks Z hφ 0]
    with w hw hreal
  obtain ⟨n',B',hn,-,e⟩ := hreal
  have e' : boxRedraw X Z a b (clocksOf X.N X.B w.1) (clocksOf X.N X.B w.2) = fieldOf n' B' := e
  have hw' : fieldOf n' B' ∉ V := fun q => hw (by
    change boxRedraw X Z a b (clocksOf X.N X.B w.1) (clocksOf X.N X.B w.2) ∈ V
    rw [e']
    exact q)
  rw [e']
  have k := not_not.1 (mt (hc _ (Cell.field_sites hn.1 B')) hw')
  have r : fieldOf (Cell.Competition.countsOf (fieldOf n' B')) (Cell.markOf (fieldOf n' B')) = fieldOf n' B' :=
    Cell.Slab.reread_field hn.1 B'
  rwa [r] at k

end TetrominoDeposition.Mix
