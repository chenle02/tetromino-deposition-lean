/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. A zero-time interval has at most two actions.
Their total reward in normalized units and the displacements to the intermediate faces are at
most two. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofPrices
public import TetrominoDeposition.Shells.Variables.Instant
public import TetrominoDeposition.Shells.Variables.Passive

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First

open Graphical (Time Counts Clocks good)
open Shells Cuts
open Shells.Variables (Scales radius)
open Exchange (Cut cuts bulk sixOptions)
open Anchor (pre post)
universe u v
variable {d : Data} {m : Counts} {o : Cut} {s : Exchange.System} {J : Bool}
  {opt : ZeroOption} {p : History} {c : ℝ}

open Exchange.Windows (after_before zero_after layer_before before_iff)

lemma cut_faces (hs : Windows.Admissible s) (hp : s.Runs opt J p c) :
    p.On opt (before 0) ∧ p.On opt (Shells.after 0) := by
  obtain ⟨_,h1,h2⟩ := hp.1
  have hr := (Windows.clock_times hs).1
  have ha : p.On opt (before 0) :=
    ⟨layer_before _ _,h1 ▸ before_iff.mpr (neg_nonpos.mpr hs.time.1.le),
      h2 ▸ before_iff.mpr hr.le⟩
  exact ⟨ha,.inr (.inl rfl),ha.2.1.trans zero_after.le,h2 ▸ after_before.mpr hr⟩

lemma pay_steps (p : History) : pay p ≤ p.steps.length := by
  have ha (d : Decision) : Bar.actionReward d ≤ 4 := by
    unfold Bar.actionReward
    cases d.tag with
    | none => exact (by decide : (0:ℤ) ≤ 4)
    | some z =>
      have he : (Graphical.rows (1,z.2) 0).sup id = 3 := by
        rcases z with ⟨i,b⟩
        cases b <;> simp only <;> decide
      simp only [Graphical.weight,he]
      omega
  have hb (l : List Decision) : (l.map Bar.actionReward).sum ≤ 4 * (l.length : ℤ) := by
    induction l with
    | nil => simp
    | cons d t ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith [ha d]
  rw [pay,Bar.historyReward,div_le_iff₀ (by norm_num : (0 : ℝ) < 4),mul_comm]
  exact_mod_cast hb p.steps

lemma instant_bound {a : Layer} (hv : p.Valid s.axis opt) (hb : p.On opt (before 0))
    (ha : p.On opt a) (ht : time a = 0) :
    |(p.site a : ℝ) - p.site (before 0)| ≤ 2 ∧ pay (p.restrict (before 0) a) ≤ 2 := by
  have hle : before 0 ≤ a := ht ▸ Variables.before_le a
  obtain ⟨⟨hv',_,_⟩,hs⟩ := (CuttingPlanarity.cutting s.axis).1 p opt hv _ _ hb.1 ha.1
    ⟨hb.2.1,hle,ha.2.2⟩
  have hz : time (p.restrict (before 0) a).first = time (p.restrict (before 0) a).last :=
    ht.symm
  have h := (Variables.instant hv' hz 0).1
  change |((p.restrict (before 0) a).site a : ℝ) - p.site (before 0)| ≤ 2 at h
  rw [hs a ⟨hle,le_rfl⟩] at h
  exact ⟨h,(pay_steps _).trans (by exact_mod_cast Variables.instant_length hv' hz)⟩

end TetrominoDeposition.Sh.Upright.Refill.First
