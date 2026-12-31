/-
Le Chen. I12c. Uniform connection trials for the deterministic edge mark. Book, Chapter
20. The induction adapts Cell.chance_bound. The rate is chosen before the clock space.
-/
module

public import TetrominoDeposition.Sh.Gradients.Layers
public import TetrominoDeposition.Bar.RouteProof
public import TetrominoDeposition.Cell.ConnectionBound
public import TetrominoDeposition.Cell.PrefixMarks

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Cuts.Gradient

open Graphical (Counts Time good Clocks)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post Span)
open Witness (Datum)

universe u

variable {n : Counts} {a b c : Layer} {i j x y : ℤ} {d : Data} {S : Scales}
  {p q : History} {H t : Time} {v K R L : ℝ}

open Cell
open Bar (edgeMarks)
open Graphical (Mark)

def miss (t : Time) (m : ℕ) (x y : ℤ) : Set Counts :=
  {n | resumeAt t (n,edgeMarks) ∈ blocked m x y}

lemma miss_meas (t : Time) (m : ℕ) (x y : ℤ) : MeasurableSet (miss t m x y) :=
  (blocked_meas _ _ _).preimage ((resume_meas t).comp
    (measurable_id.prodMk (measurable_const (a := edgeMarks))))

def Rate (r : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ (t : Time) (m : ℕ) (x y : ℤ),
    P.real {ω | N ω ∈ miss t m x y} ≤ Real.exp (|((x-y:ℤ):ℝ)|-r*m)

lemma rate : ∃ r : ℝ, 0 < r ∧ Rate.{u} r := by
  let g : Mark := (1,true)
  let μ := Measure.dirac g
  have h₀ : trialProb μ g = Real.exp (-1) := by simp [trialProb,μ,measureReal_def]
  have hp : 0 < trialProb μ g := h₀.symm ▸ Real.exp_pos _
  have hp' : trialProb μ g ≤ 1 := by rw [h₀]; exact Real.exp_le_one_iff.mpr (by norm_num)
  obtain ⟨r,hr,he⟩ := trial_rate hp hp'
  refine ⟨r,hr,?_⟩
  intro Ω _ P _ N hN t m x y
  have h : Graphical.Inputs μ P N (fun _ => edgeMarks) := Bar.edgeInputs Ω P N hN
  refine Eq.trans_le (fresh_mass h t _ (blocked_meas m x y)) ?_
  change chance P N (fun _ => edgeMarks) m x y ≤ _
  induction m generalizing x with
  | zero =>
    have hl : chance P N (fun _ => edgeMarks) 0 x y ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    exact hl.trans (Real.one_le_exp_iff.mpr (by simp))
  | succ m ih =>
    by_cases eq : x = y
    · subst y
      exact (stay_free h m.succ x).trans (Real.exp_pos _).le
    obtain ⟨i,z,hs,had⟩ := move_anchor (g := g) (.inl rfl) x y eq
    refine (missed_step h hs m y).trans ?_
    rw [← advance_decay he had m]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih z) hp.le)
      (mul_le_mul_of_nonneg_left (ih x) (sub_nonneg.mpr hp'))

lemma route (U : UprightPaths.{u}) (hn : good n) {m : ℕ} (h : n ∉ miss t m x y) :
    ∃ p, path n (pre (t+m)) (pre t) p ∧ p.start = y ∧ p.finish = x := by
  have hp := not_lt.mp (mt (blocked_shift hn edgeMarks t m x y).mpr h)
  obtain ⟨k,_,cs,hc⟩ := optimal_weight hn le_self_add
    (ne_bot_of_gt ((WithBot.bot_lt_coe (0 : ℤ)).trans_le hp))
  obtain ⟨p,hp,hy,hx,_⟩ := ((U.agreement n hn).2 t (t+m) le_self_add y).1 x cs _
    |>.mp (Witness.forward hc)
  exact ⟨p,hp,hy,hx⟩

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
