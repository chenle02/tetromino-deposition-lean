/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Past.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Step
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.UprightSpatial.Moments

open Graphical Upright
open Cell (initialWindow)
open Speed

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Ages

variable {ν : Measure (Profile ℝ)} {p : ℝ≥0∞}

def pastDiff (N : Ω → Counts) (n : ℕ) (t : Time) (z : Profile ℝ × Ω) : ℝ :=
  repin (xi (3/4) (N z.2) t 0) n - repin (run (3/4) (N z.2) full 0 z.1 t) n

lemma past_converges (hpast : Tilts.CommonPast.{u} 0 ν) (hn : Clocks P N)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (n : ℕ) :
    (∀ t, MemLp (pastDiff N n t) p (ν.prod P)) ∧
    Tendsto (fun t => lpNorm (pastDiff N n t) p (ν.prod P)) atTop (𝓝 0) := by
  induction n with
  | zero =>
    have hz (t : Time) : pastDiff N 0 t = 0 := by
      funext z
      simp [pastDiff,repin]
    simp only [hz,lpNorm_zero,MemLp.zero,implies_true,true_and]
    exact tendsto_const_nhds
  | succ n ih =>
    let d := fun (t : Time) (z : Profile ℝ × Ω) =>
      Equilibrium.bond N t 0 n z.2 - grad (run (3/4) (N z.2) full 0 z.1 t) n
    obtain ⟨m,h⟩ := hpast Ω P N hn p hp hp' n
    have eq (t : Time) : pastDiff N (n+1) t = pastDiff N n t + d t := by
      funext z
      simp only [pastDiff,repin,d,Pi.add_apply,Equilibrium.bond,grad,Nat.cast_add,Nat.cast_one]
      ring
    have ht : Tendsto (fun t => lpNorm (d t) p (ν.prod P)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,ENNReal.toReal_zero,toReal_eLpNorm,d] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    refine ⟨fun t => (eq t).symm ▸ (ih.1 t).add (m t), ?_⟩
    have ht' := ih.2.add ht
    rw [add_zero] at ht'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun t => lpNorm_nonneg) fun t => ?_
    rw [eq]
    exact lpNorm_add_le (ih.1 t) hp

def flatDiff (N : Ω → Counts) (n : ℕ) (t : Time) (ω : Ω) : ℝ :=
  field N t 0 n ω - field N t 0 0 ω

lemma norm_limit (hm : ScoreMaxima) (ha : Equilibrium.Attains.{u} 0 ν) (hc : Tilts.CommonPast.{u} 0 ν)
    (hn : Clocks P N) (hp : 1 ≤ p) (hp' : p ≠ ∞) (n : ℕ)
    (hf : ∀ t : Time, 0 < t → MemLp (flatDiff N n t) p P) :
    MemLp (fun z : Profile ℝ => z n) p ν ∧
      Tendsto (fun t => lpNorm (flatDiff N n t) p P) atTop
        (𝓝 (lpNorm (fun z : Profile ℝ => z n) p ν)) := by
  let _ := ha.1
  let μ := ν.prod P
  let Y := fun (t : Time) (z : Profile ℝ × Ω) => repin (run (3/4) (N z.2) full 0 z.1 t) n
  let X := fun t => flatDiff N n t ∘ (Prod.snd : Profile ℝ × Ω → Ω)
  let Z := fun z : Profile ℝ => z n
  have hs : MeasurePreserving (Prod.snd : Profile ℝ × Ω → Ω) μ P := measurePreserving_snd
  have hy (t) : IdentDistrib (Y t) Z μ ν :=
    ((ha.2.2.2.2.2 Ω P N hn t).identDistrib HasLaw.id).comp (show Measurable Z by fun_prop)
  have eq (t) : X t - Y t =ᵐ[μ] pastDiff N n t := by
    filter_upwards [hs.quasiMeasurePreserving.ae (depth_and_good hn).2] with z hz
    simp only [X,Y,Pi.sub_apply,Function.comp_apply,flatDiff,pastDiff,repin,flat_score hm hz,
      BarTest.free,field]
  obtain ⟨m,ht⟩ := past_converges hc hn hp hp' n
  have mx (t) (h : 0 < t) : MemLp (X t) p μ := (hf t h).comp_measurePreserving hs
  have my (t) (h : 0 < t) : MemLp (Y t) p μ := by
    have g := (mx t h).sub ((m t).ae_eq (eq t).symm)
    rwa [sub_sub_cancel] at g
  refine ⟨(hy 1).memLp_snd (my 1 one_pos), ?_⟩
  have lo := tendsto_const_nhds (x:=lpNorm Z p ν) |>.sub ht
  have hi := tendsto_const_nhds (x:=lpNorm Z p ν) |>.add ht
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:Time)] with t ht'
    have hu := lpNorm_le_lpNorm_add_lpNorm_sub (f:=Y t) (mx t ht') hp
    rw [← toReal_eLpNorm,(hy t).eLpNorm_eq,toReal_eLpNorm,
      show lpNorm (X t) p μ = lpNorm (flatDiff N n t) p P from
        congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (hf t ht').aestronglyMeasurable hs),
      ← toReal_eLpNorm (f:=X t-Y t),eLpNorm_congr_ae (eq t),toReal_eLpNorm] at hu
    exact sub_le_iff_le_add.mpr hu
  · filter_upwards [eventually_gt_atTop (0:Time)] with t ht'
    have hu := lpNorm_le_lpNorm_add_lpNorm_sub' (f:=X t) (my t ht') hp
    rw [← toReal_eLpNorm (f:=Y t),(hy t).eLpNorm_eq,toReal_eLpNorm,
      show lpNorm (X t) p μ = lpNorm (flatDiff N n t) p P from
        congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (hf t ht').aestronglyMeasurable hs),
      ← toReal_eLpNorm (f:=X t-Y t),eLpNorm_congr_ae (eq t),toReal_eLpNorm] at hu
    exact hu

end TetrominoDeposition.Sh.UprightSpatial.Moments
