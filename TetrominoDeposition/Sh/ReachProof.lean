/-
Le Chen. P:sh-chord, U1, the reach: proof of `Sh.ChordReachLaw`. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ReachRate
public import TetrominoDeposition.Sh.ReachLimit
public import TetrominoDeposition.Sh.ReachJumps

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell Landing Reach

namespace Reach

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} {e : Bool} {t : Time} {y : ℤ} {ζ : ℂ}
  {n : Counts} {b : Marks} {s : ℝ}

lemma reach_interval (hn : good n) (b : Marks) (t : Time) (y : ℤ) :
    chordReach n b t y = Icc (y - out false n b 0 t y) (y + out true n b 0 t y) := by
  ext x
  exact interval hn (zero_le : (0:Time) ≤ t)

lemma right_eq (hn : good n) (b : Marks) (t : Time) (y : ℤ) :
    chordRight n b t y = out true n b 0 t y := by
  rw [chordRight,reach_interval hn,csSup_Icc (by omega)]; omega

lemma left_eq (hn : good n) (b : Marks) (t : Time) (y : ℤ) :
    chordLeft n b t y = out false n b 0 t y := by
  rw [chordLeft,reach_interval hn,csInf_Icc (by omega)]; omega

lemma gen_exp (h : Inputs μ P N B) (hζ : ‖ζ‖ = 1) (e : Bool) (t : Time) (y : ℤ) :
    gen P N B e ζ t y = Complex.exp (t * rate μ e ζ 0) := by
  rw [gen_shift h]
  exact exp_of_small (fun s t => gen_add h hζ e s t 0) (fun s _ => gen_small h hζ s) t

lemma out_law [IsProbabilityMeasure μ] (h : Inputs μ P N B) (hμ : 0 < chordClock μ) (hs : 0 ≤ s)
    (e : Bool) (y : ℤ) :
    HasLaw (fun ω => out e (N ω) (B ω) 0 (chordTime μ s) y) (chordJumpLaw μ s) P := by
  have m : AEMeasurable (fun ω => out e (N ω) (B ω) 0 (chordTime μ s) y) P := by
    refine ((reading_meas e (chordTime μ s) y).comp (record_meas h)).aemeasurable.congr ?_
    filter_upwards [good_ae h] with ω hw
    exact reading_eq hw _
  have : IsProbabilityMeasure (P.map fun ω => out e (N ω) (B ω) 0 (chordTime μ s) y) :=
    (Measure.isProbabilityMeasure_map_iff m).2 inferInstance
  refine ⟨m,law_ext fun ζ hζ => ?_⟩
  rw [integral_map m (Measurable.of_discrete).aestronglyMeasurable]
  change gen P N B e ζ (chordTime μ s) y = _
  rw [gen_exp h hζ,rate,rate_sum hμ,law_power hμ hs]
  congr 1
  have c : (chordClock μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  rw [chordTime,Real.coe_toNNReal _ (div_nonneg hs hμ.le)]
  push_cast; field_simp

end Reach

/-- **U1, the reach.** -/
theorem chordReachLaw.{w} : ChordReachLaw.{w} := by
  refine ⟨fun n hn b y => ⟨fun t => ?_,fun r t hrt x hx => ?_⟩,?_⟩
  · rw [right_eq hn,left_eq hn]; exact reach_interval hn b t y
  · exact grows hn (zero_le : (0:Time) ≤ r) hrt hx
  intro μ _ hμ Ω _ P _ N B h s hs y R hR
  have key (e : Bool) (he : ∀ n, good n → ∀ b t y, R n b t y = out e n b 0 t y) :
      HasLaw (fun ω => R (N ω) (B ω) (chordTime μ s) y) (chordJumpLaw μ s) P := by
    refine (out_law h hμ hs e y).congr ?_
    filter_upwards [good_ae h] with ω hw
    exact he _ hw _ _ _
  have law : HasLaw (fun ω => R (N ω) (B ω) (chordTime μ s) y) (chordJumpLaw μ s) P := by
    rcases hR with rfl | rfl
    · exact key true fun n hn b t y => right_eq hn b t y
    · exact key false fun n hn b t y => left_eq hn b t y
  obtain ⟨i,m⟩ := law_mean hμ hs
  have mc : AEStronglyMeasurable (fun k : ℕ => (k:ℝ)) (chordJumpLaw μ s) :=
    (Measurable.of_discrete).aestronglyMeasurable
  refine ⟨law,?_,?_⟩
  · rw [← law.map_eq] at i mc
    exact (integrable_map_measure mc law.aemeasurable).1 i
  · refine Eq.trans ?_ m
    rw [← law.map_eq] at mc ⊢
    exact (integral_map law.aemeasurable mc).symm

end TetrominoDeposition.Sh
