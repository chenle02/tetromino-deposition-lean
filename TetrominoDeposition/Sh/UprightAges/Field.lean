/-
Le Chen. T:sh-order, I16. The flat bar as an evolution from the profile zero, its
translation in space, and the moments of its increments at every left end. The bar's copy of
`AnchorMixedTransfer.Gradients` and `Adjacent.Flat`.
-/
module

public import TetrominoDeposition.Sh.UprightWalkTarget
public import TetrominoDeposition.Sh.UprightInverseTarget
public import TetrominoDeposition.Sh.Adjacent.Flat
public import TetrominoDeposition.Sh.Adjacent.Confine

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Sh.Upright.Age

open Graphical Speed Ages Endgame Gaussian.Transfer

universe u

/-- The flat profile of the bar at age t. -/
def flat {Ω : Type*} (N : Ω → Counts) (t : Time) (ω : Ω) : Profile ℝ :=
  run (3/4) (N ω) full 0 0 t

/-- `FlatMoments` with a given constant at each order. -/
def Moments (C : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t → ∀ j : ℕ, 1 ≤ j →
      let X := fun ω => field N t 0 j ω - field N t 0 0 ω
      MemLp X (ENNReal.ofReal p) P ∧ lpNorm X (ENNReal.ofReal p) P ≤ C p * √(j : ℝ)

/-- The upper bound of `ProfileMoments` for one law, with a given constant at each order. -/
def Roughness (σ : Gaussian.Law) (C : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∀ n : ℕ, 1 ≤ n → MemLp (fun f : Profile ℝ => f n) (ENNReal.ofReal p) σ ∧
    lpNorm (fun f : Profile ℝ => f n) (ENNReal.ofReal p) σ ≤ C p * √(n : ℝ)

/-- `Inverse.Gradient` for one law, with given constants. -/
def GradientBound (σ : Gaussian.Law) (b : ℝ → ℝ) (C t₀ : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ (t : ℝ) →
      let D := fun z : Profile ℝ × Ω =>
        |grad (run (3/4) (N z.2) full 0 z.1 t) 0 - Equilibrium.bond N t 0 0 z.2|
      Integrable D (σ.prod P) ∧ ∫ z, D z ∂σ.prod P ≤ C / b t

variable {n : Counts}

lemma score_run (hn : good n) (t : Time) (i : ℤ) :
    score (3/4) n full i (Cell.initialWindow t) .output 0 = run (3/4) n full 0 0 t i := by
  rw [← incoming hn, zero_mul, sub_zero]
  have : (fun x : ℤ => (0 : ℝ) * x) = 0 := by funext x; simp
  rw [this]
  rfl

lemma run_moved (hn : good n) (i : ℤ) (t : Time) (X : Profile ℝ) :
    run (3/4) (shift i n) full 0 (shift i X) t = shift i (run (3/4) n full 0 X t) :=
  translate_flow (reads_step (3/4)) hn (Cell.marks full) i 0 X t

lemma run_pinned (hn : good n) (X : Profile ℝ) (t : Time) (y : ℤ) :
    run (3/4) n full 0 (repin X) t y = run (3/4) n full 0 X t y - X 0 := by
  have h := Slab.run_shift (ρ := 3/4) (b := full) (s := 0) (t := t) (y := y) (X := X) hn (-X 0)
  exact h

lemma grad_moved (hn : good n) (i : ℤ) (hi : good (shift i n)) (X : Profile ℝ) (t : Time) :
    grad (run (3/4) (shift i n) full 0 (repin (shift i X)) t) 0 =
      grad (run (3/4) n full 0 X t) i := by
  unfold grad
  rw [run_pinned hi, run_pinned hi, run_moved hn, sub_sub_sub_cancel_right]
  simp [shift, add_comm]

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

lemma flat_measurable (hN : Measurable N) (t : Time) : Measurable (flat N t) := by
  refine Measurable.of_eval fun i => ?_
  obtain ⟨R, hR, e⟩ := causal (3/4) 0 t i
  unfold flat run
  simp_rw [e]
  exact hR.comp (((measurable_stopped t).comp (hN.prodMk measurable_const)).prodMk
    measurable_const)

variable [IsProbabilityMeasure P]

lemma field_flat (hN : Clocks P N) :
    ∀ᵐ ω ∂P, ∀ (t : Time) (i : ℤ), field N t 0 i ω = flat N t ω i :=
  (depth_and_good hN).2.mono fun _ h t i => score_run h t i

lemma flat_moved (hN : Clocks P N) (y : ℤ) :
    ∀ᵐ ω ∂P, ∀ (t : Time) (i : ℤ), flat (shift y ∘ N) t ω i = flat N t ω (i + y) :=
  (depth_and_good hN).2.mono fun _ h t i => congrFun (run_moved h y t 0) i

/-- I8d at every left end, by translation of the clocks. -/
lemma flat_moments {C : ℝ → ℝ} (hC : Moments.{u} C) (hN : Clocks P N) {t : Time} (ht : 0 < t) :
    Cell.SpatialMoments P (flat N t) fun p => C p ^ (p : ℝ) := by
  intro p hp y m hm
  have hy := Transfer.translated_clocks hN y
  obtain ⟨mem, le⟩ := (hC p (by exact_mod_cast (by omega : 1 ≤ p))) Ω P _ hy t ht m hm
  obtain ⟨h1, h2, h3⟩ := Adjacent.norm_moment (by omega) hm mem le
  have e : (fun ω => field (shift y ∘ N) t 0 m ω - field (shift y ∘ N) t 0 0 ω) =ᵐ[P]
      fun ω => flat N t ω (y + m) - flat N t ω y := by
    filter_upwards [field_flat hy, flat_moved hN y] with ω a b
    rw [a, a, b, b, zero_add, add_comm]
  have e' := e.mono fun ω h => congrArg (fun x : ℝ => |x| ^ (p : ℝ)) h
  exact ⟨h1.congr e, h2.congr e', (integral_congr_ae e').symm.trans_le h3⟩

omit [MeasurableSpace Ω] in
lemma bond_flat (N : Ω → Counts) (t : Time) (i : ℤ) (ω : Ω) :
    Equilibrium.bond N t 0 i ω = grad (flat N t ω) i := by
  have : (fun x : ℤ => (0 : ℝ) * x) = 0 := by funext x; simp
  unfold Equilibrium.bond xi flat
  rw [this]

variable {σ : Gaussian.Law} {b : ℝ → ℝ} {C t₀ : ℝ}

/-- The gradient bound at every bond, on shifted clocks and the shifted profile. -/
lemma all_bonds (hN : Clocks P N) (hs : Equilibrium.Attains.{u} 0 σ)
    (h : GradientBound.{u} σ b C t₀) (t : Time) (ht : t₀ ≤ t) (i : ℤ) :
    let E := fun z : Profile ℝ × Ω =>
      jump (repin (run (3/4) (N z.2) full 0 z.1 t)) (flat N t z.2) i
    Integrable E (σ.prod P) ∧ (∫ z, E z ∂σ.prod P) ≤ C / b t := by
  let _ := hs.1
  have hi := Transfer.translated_clocks hN i
  let τ := fun X : Profile ℝ => repin (shift i X)
  have mp : MeasurePreserving τ σ σ := by
    refine ⟨Measurable.of_eval fun x => ?_, (hs.2.2.1 i).map_eq⟩
    exact (measurable_pi_apply (x+i)).sub (measurable_pi_apply (0+i))
  have law := (mp.prod (MeasurePreserving.id P)).hasLaw
  let D := fun z : Profile ℝ × Ω =>
    |grad (run (3/4) ((shift i ∘ N) z.2) full 0 z.1 t) 0 -
      Equilibrium.bond (shift i ∘ N) t 0 0 z.2|
  obtain ⟨hint, he⟩ := h Ω P _ hi t ht
  intro E
  have e : E =ᵐ[σ.prod P] D ∘ Prod.map τ id := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (((depth_and_good hN).2.and (depth_and_good hi).2).and (flat_moved hN i))] with z hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    change good (shift i (N z.2)) at h2
    simp only [E, D, Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, τ]
    rw [grad_moved h1 i h2, bond_flat]
    simp only [jump, grad, repin, h3, sub_sub_sub_cancel_right, zero_add]
    rw [add_comm (1 : ℤ) i]
  exact ⟨(law.integrable_comp hint).congr e.symm, (integral_congr_ae e).trans_le
    ((law.integral_comp hint.aestronglyMeasurable).trans_le he)⟩

end TetrominoDeposition.Sh.Upright.Age
