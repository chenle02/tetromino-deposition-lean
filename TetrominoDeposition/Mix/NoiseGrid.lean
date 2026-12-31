/-
Le Chen. A scheme on a regular grid of times. It reads the clocks and the noise only
at the grid times, so it is measurable. Its values converge to the tree of NoiseValue.
-/
module

public import TetrominoDeposition.Mix.NoiseValue
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section
noncomputable section

open MeasureTheory Function Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time Profile ring regular tick mesh)

variable {r : ℝ} {n : Counts} {w : Noise} {f : Profile ℝ} {t d : Time} {e : Bool}
  {x : ℤ} {y : ℝ} {i j : ℕ}

/-- Heights at the times i d. In a cell without a change of its count a site follows the
noise. Otherwise it takes the largest of three, with the reward r for itself. -/
def grid (r : ℝ) (n : Counts) (w : Noise) (f : Profile ℝ) (d : Time) : ℕ → Profile ℝ
  | 0 => f
  | i + 1 => fun x =>
    if n x (tick 0 d i) = n x (tick 0 d (i + 1)) then
      grid r n w f d i x + (w x (tick 0 d (i + 1)) - w x (tick 0 d i))
    else max (grid r n w f d i x + r)
      (max (grid r n w f d i (x + -1)) (grid r n w f d i (x + 1)))

lemma grid_succ (r : ℝ) (n : Counts) (w : Noise) (f : Profile ℝ) (d : Time) (i : ℕ) (x : ℤ) :
    grid r n w f d (i + 1) x = if n x (tick 0 d i) = n x (tick 0 d (i + 1)) then
      grid r n w f d i x + (w x (tick 0 d (i + 1)) - w x (tick 0 d i))
    else max (grid r n w f d i x + r)
      (max (grid r n w f d i (x + -1)) (grid r n w f d i (x + 1))) := rfl

lemma grid_measurable (r : ℝ) (d : Time) (i : ℕ) (x : ℤ) :
    Measurable fun z : Counts × Noise × Profile ℝ => grid r z.1 z.2.1 z.2.2 d i x := by
  have mf (x : ℤ) : Measurable fun z : Counts × Noise × Profile ℝ => z.2.2 x :=
    (measurable_pi_apply x).comp measurable_snd.snd
  have mn (x : ℤ) (t : Time) : Measurable fun z : Counts × Noise × Profile ℝ => z.1 x t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply x).comp measurable_fst)
  have mw (x : ℤ) (t : Time) : Measurable fun z : Counts × Noise × Profile ℝ => z.2.1 x t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply x).comp measurable_snd.fst)
  induction i generalizing x with
  | zero => exact mf x
  | succ i ih =>
    refine Measurable.ite ?_ ((ih x).add ?_) (((ih x).add_const r).max ((ih _).max (ih _)))
    · exact measurableSet_eq_fun (mn x _) (mn x _)
    · exact (mw x _).sub (mw x _)

lemma grid_follow (hn : regular n) (hij : i ≤ j)
    (q : ∀ v ∈ Ioc (tick 0 d i) (tick 0 d j), ¬ ring n x v) :
    grid r n w f d j x = grid r n w f d i x + (w x (tick 0 d j) - w x (tick 0 d i)) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have m := Graphical.tick_mono 0 d
    have e₁ := ih fun v hv => q v ⟨hv.1, hv.2.trans (m j.le_succ)⟩
    have e₂ : n x (tick 0 d j) = n x (tick 0 d (j + 1)) := quiet_count hn (m j.le_succ)
      fun v hv => q v ⟨(m hij).trans_lt hv.1, hv.2⟩
    rw [grid_succ, ite_eq_left e₂, e₁]
    ring

/-- Grid times that end a window: equal to t if it is closed, below t and close to it if not. -/
def Near (e : Bool) (t : Time) (τ : ℕ → Time) : Prop :=
  if e then ∀ᶠ m in atTop, τ m = t else (∀ᶠ m in atTop, τ m < t) ∧ Tendsto τ atTop (𝓝 t)

lemma Near.top {τ : ℕ → Time} (h : Near e t τ) (hw : IsCadlag (w x)) :
    Tendsto (fun m => w x (τ m)) atTop (𝓝 (topValue e (w x) t)) := by
  cases e
  · exact (left_tendsto hw t).comp (tendsto_nhdsWithin_iff.2 ⟨h.2, h.1⟩)
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [show ∀ᶠ m in atTop, τ m = t from h] with m hm
    rw [hm]
    rfl

lemma Near.inside {τ : ℕ → Time} (h : Near e t τ) :
    ∀ᶠ m in atTop, ∀ v ∈ Ioc 0 (τ m), v ∈ window e 0 t := by
  cases e
  · filter_upwards [h.1] with m hm v hv
    exact ⟨hv.1, hv.2.trans_lt hm⟩
  · filter_upwards [show ∀ᶠ m in atTop, τ m = t from h] with m hm v hv
    exact ⟨hv.1, hv.2.trans hm.le⟩

lemma Near.reach {τ : ℕ → Time} (h : Near e t τ) {u : Time} (hu : u ∈ window e 0 t) :
    ∀ᶠ m in atTop, u ≤ τ m := by
  cases e
  · exact (h.2.eventually_const_lt hu.2).mono fun _ => le_of_lt
  · filter_upwards [show ∀ᶠ m in atTop, τ m = t from h] with m hm
    exact hu.2.trans hm.ge

theorem NoiseValue.grid_tendsto (hv : NoiseValue r n w 0 f e t x y) (hn : regular n)
    (hw : ∀ i, IsCadlag (w i)) {d : ℕ → Time} (hd : Tendsto d atTop (𝓝 0)) (j : ℕ → ℕ)
    (near : Near e t fun m => tick 0 (d m) (j m)) :
    Tendsto (fun m => grid r n w f (d m) (j m) x) atTop (𝓝 y) := by
  induction hv generalizing j with
  | @stop e t x no =>
    refine (((near.top (hw x)).sub_const (w x 0)).const_add (f x)).congr' ?_
    filter_upwards [near.inside] with m hm
    have := grid_follow (r := r) (w := w) (f := f) hn (Nat.zero_le (j m)) (x := x) (d := d m)
      fun v hv => no v (hm v (by simpa using hv))
    simpa [grid] using this.symm
  | @step e t x u hu hr hl v child ih =>
    have loc : ∀ m, ∃ i, u ≤ tick 0 (d m) (j m) →
        i < j m ∧ tick 0 (d m) i < u ∧ u ≤ tick 0 (d m) (i + 1) := by
      intro m
      by_cases h : u ≤ tick 0 (d m) (j m)
      · obtain ⟨i, hi⟩ := Graphical.locate hr.1 h
        exact ⟨i, fun _ => hi⟩
      · exact ⟨0, fun q => (h q).elim⟩
    choose i hi using loc
    have hi := (near.reach hu).mono fun m h => hi m h
    have lower : Tendsto (fun m => tick 0 (d m) (i m)) atTop (𝓝 u) := by
      have l : Tendsto (fun m => u - d m) atTop (𝓝 u) := by simpa using hd.const_sub u
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
      · filter_upwards [hi] with m hm
        exact tsub_le_iff_right.2 (hm.2.2.trans_eq (Graphical.tick_succ _ _ _))
      · filter_upwards [hi] with m hm using hm.2.1.le
    have upper : Tendsto (fun m => tick 0 (d m) (i m + 1)) atTop (𝓝 u) := by
      simp only [Graphical.tick_succ]
      simpa using lower.add hd
    have wu : Tendsto (fun m => w x (tick 0 (d m) (i m + 1))) atTop (𝓝 (w x u)) := by
      have c : ContinuousWithinAt (w x) (Ici u) u :=
        continuousWithinAt_Ioi_iff_Ici.1 ((hw x).1 u)
      exact c.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨upper, hi.mono fun m hm => hm.2.2⟩)
    have low : Near false u fun m => tick 0 (d m) (i m) := ⟨hi.mono fun m hm => hm.2.1, lower⟩
    have ch := fun c hc => ih c hc i low
    have c0 := ch 0 (by simp)
    rw [add_zero] at c0
    refine (((near.top (hw x)).sub wu).add
      ((c0.add_const r).max ((ch (-1) (by simp)).max (ch 1 (by simp))))).congr' ?_
    filter_upwards [hi, near.inside] with m hm hin
    have move : n x (tick 0 (d m) (i m)) ≠ n x (tick 0 (d m) (i m + 1)) := by
      have h₁ := (hn x).2.1.le_leftLim hm.2.1
      have h₂ := (hn x).2.1 hm.2.2
      have := hr.2
      omega
    rw [grid_follow hn (Nat.succ_le_of_lt hm.1) fun v hv hr' =>
      (hm.2.2.trans_lt hv.1).not_ge (hl v (hin v ⟨bot_le.trans_lt hv.1, hv.2⟩) hr'),
      Nat.succ_eq_add_one, grid_succ, ite_eq_right move]
    ring

/-- The reader: the upper limit of the scheme on the grid of m cells up to t. -/
def noiseFlow (r : ℝ) (z : Counts × Noise × Profile ℝ) (x : ℤ) (t : Time) : ℝ :=
  limsup (fun m : ℕ => grid r z.1 z.2.1 z.2.2 (mesh 0 t m) m x) atTop

theorem noiseFlow_measurable (r : ℝ) (x : ℤ) (t : Time) :
    Measurable fun z => noiseFlow r z x t :=
  Measurable.limsup fun m => grid_measurable r (mesh 0 t m) m x

theorem NoiseValue.flow_eq (hv : NoiseValue r n w 0 f true t x y) (hn : regular n)
    (hw : ∀ i, IsCadlag (w i)) : noiseFlow r (n, w, f) x t = y := by
  refine (hv.grid_tendsto hn hw (Graphical.mesh_small 0 t) id ?_).limsup_eq
  change ∀ᶠ m in atTop, tick 0 (mesh 0 t m) m = t
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact Graphical.tick_end bot_le hm

end TetrominoDeposition.Mix
