/-
Le Chen. T:sh-order, I10g. P:sh-bar-count IV.2. Book, Chapter 20. Moving a tested band
into the observed past. Uses Shells.AxisShift, Shells.Variables.TransferLaw and
Shells.HistoryJoin.Read.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofPass
public import TetrominoDeposition.Sh.UprightShellsProofTesting
public import TetrominoDeposition.Sh.UprightSlabCostsProofWorld
public import TetrominoDeposition.Shells.Costs.Forms

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

open Graphical (Time Counts Clocks regular ring)
open Cell (AxisZ RecordZ stored)
open Sh (full)

universe u

/-- Place the origin a unit beyond the right face. The deleted launch
at the new origin cannot change either face of the observed band. -/
def origin (I : Band) : ℝ := right I + 1

structure Shift where
  move : Band → AxisZ → AxisZ
  meas : ∀ I, Measurable (move I)
  reg : ∀ I X, RegularAxis X → RegularAxis (move I X)
  past : ∀ I X, RegularAxis X → ∀ t : ℝ, t < 0 → ∀ z,
    Launch (move I X) t z ↔ Launch X (t + origin I) z
  law : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N →
    let Q := P.map (stored N (fun _ => full))
    ∀ I, MeasurePreserving (move I) (Q.prod Q) (Q.prod Q)

lemma shift_exists : Nonempty Shift.{u} := by
  obtain ⟨C,meas,reg,law⟩ := axisShift.{u}
  refine ⟨fun I => C (origin I) 0, ?_, fun I X hx => (reg _ _ X hx).1, ?_, ?_⟩
  · intro I
    exact meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  · intro I X hx t ht z
    have h := (reg (origin I) 0 X hx).2 t z.1 z.2
    rwa [add_zero, and_iff_right ht.ne] at h
  · intro Ω _ P _ N hn Q I
    exact (law 1 Ω P N (fun _ => full) (Mix.plain_clocks hn) (origin I) 0).1

namespace Shift

variable (s : Shift.{u}) (I : Band)

def counts (X : AxisZ) : Counts := total (s.move I X).2

lemma measurable : Measurable (s.counts I) :=
  total_meas.comp (measurable_snd.comp (s.meas I))

lemma regular_counts {X : AxisZ} (hx : RegularAxis X) : regular (s.counts I X) := by
  obtain ⟨n,m,b,c,_,h,hx'⟩ := s.reg I X hx
  rw [counts,hx',total_store]
  exact h

/-- For arbitrary regular records, a jump of the total count is a
launch in one of the two colours. No full-mark condition is used here. -/
lemma jump_iff {X : AxisZ} (hx : RegularAxis X) (i : ℤ) (t : Time) (ht : 0 < t) :
    ring (s.counts I X) i t ↔ ∃ e, Launch X (-(t:ℝ) + origin I) (i,e) := by
  have he (e : Bool) := s.past I X hx (-(t:ℝ)) (neg_lt_zero.mpr ht) (i,e)
  simp_rw [← he]
  obtain ⟨n,m,b,c,_,hm,hh⟩ := s.reg I X hx
  have ht₀ : (0:ℝ) ≤ (t:ℝ) := t.2
  simp only [counts,hh,total_store,launch_stored,ite_eq_right
    (not_lt.mpr (neg_nonpos.mpr ht₀)),abs_neg,abs_of_nonneg ht₀,
    Real.toNNReal_coe, Cell.stream_ring hm]
  exact ⟨fun h => ⟨_,h,rfl⟩, fun ⟨_,h,_⟩ => h⟩

/-- The event restricted to a half-record may be evaluated by first
putting that record back on the original band, zero elsewhere. -/
lemma local_event {A : Set Counts} (ha : ∀ n m, regular n → regular m →
    (∀ i (t : Time), 1 ≤ t → (t : ℝ) ≤ ((1 : Time) : ℝ) + span I →
      (ring n i t ↔ ring m i t)) → (n ∈ A ↔ m ∈ A)) :
    (Costs.slabOf I).Local (fun X => s.counts I X ∈ A) := by
  intro X Y hx hy h
  apply propext
  refine ha _ _ (s.regular_counts I hx) (s.regular_counts I hy) ?_
  intro i t hl hu
  have ht : 0 < t := zero_lt_one.trans_le hl
  rw [s.jump_iff I hx i t ht, s.jump_iff I hy i t ht]
  refine exists_congr fun e => h _ ?_ (i,e) (mem_univ _)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast hl
  rw [NNReal.coe_one] at hu
  change -(t:ℝ) + origin I ∈ Icc (left I) (left I + span I)
  rw [Costs.right_eq, origin]
  constructor <;> linarith [Costs.right_eq I]

end Shift
end TetrominoDeposition.Shells.Variables.BarSwap
