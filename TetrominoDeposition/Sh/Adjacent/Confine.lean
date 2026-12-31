/-
Le Chen. T:sh-order, SQ3 unit W2. The flat anchors and their confined copies: the loss by the
restriction of the paths, and the independence over separated sets of sites. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorMixedTransfer.Gradients
public import TetrominoDeposition.Sh.SlabLocalClosure
public import TetrominoDeposition.Sh.Slab.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set

namespace TetrominoDeposition.Sh.Adjacent

open Graphical Endgame
open Transfer (flatField)

universe u

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {Q : Measure Ω'}

/-- A moment read through a map that preserves the measure. -/
lemma moment_pull {T : Ω' → Ω} (hT : HasLaw T P Q) {Y : Ω → ℝ} {q C w : ℝ}
    (h : Moment P Y q C w) : Moment Q (fun s => Y (T s)) q C w :=
  ⟨AEMeasurable.comp_aemeasurable (by rw [hT.map_eq]; exact h.1) hT.aemeasurable,
    hT.integrable_comp h.2.1,
    (hT.integral_comp h.2.1.aestronglyMeasurable).trans_le h.2.2⟩

lemma moment_zero {Y : Ω → ℝ} {q C w : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (h : Y =ᵐ[P] 0) : Moment P Y q C w := by
  have e : (fun ω => |Y ω| ^ q) =ᵐ[P] fun _ => (0 : ℝ) := h.mono fun ω hω => by
    simp only [hω, Pi.zero_apply, abs_zero]
    exact Real.zero_rpow (by linarith)
  refine ⟨aemeasurable_zero.congr h.symm, (integrable_zero _ _ _).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_zero]
  positivity

/-- The flat profile has no oscillation. -/
lemma flat_osc : Oscillation (Measure.dirac (0 : Profile ℝ)) := by
  refine fun q hq => ⟨1, one_pos, fun n _ y =>
    moment_zero hq zero_le_one (Real.sqrt_nonneg _) ?_⟩
  rw [EventuallyEq, ae_dirac_eq, eventually_pure]
  simp [Gaussian.oscillation]

/-- The confined copy of the flat anchor at y. -/
def boxField (N : Ω → Counts) (r : ℕ) (t : Time) (y : ℤ) (ω : Ω) : ℝ :=
  boxed 1 .path y r (N ω) full t 0

omit [MeasurableSpace Ω] in
lemma flat_run (N : Ω → Counts) (t : Time) (ω : Ω) :
    flatField N t ω = run 1 (N ω) full 0 0 t := by
  have : (fun x : ℤ => (0 : ℝ) * x) = 0 := by funext x; simp
  change run 1 (N ω) full 0 (fun x : ℤ => (0 : ℝ) * x) t = _
  rw [this]

variable [IsProbabilityMeasure P] {N : Ω → Counts}

/-- W4 for the flat start. The radius needs one small power of the time above b(t)². -/
lemma confined_loss {v : ℝ} {b : ℝ → ℝ} {A C c t₀ : ℝ} (hA : 1 ≤ A) (hC : 0 < C) (hc : 0 < c)
    (hb : SlabScale b A t₀) {a ε q : ℝ} (ha : 0 < a) (he : 0 < ε) (hq : 1 ≤ q) :
    ∃ K t₁ : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N → SlabTails 1 v b C c t₀ P N →
      ∀ t : ℕ, t₁ ≤ t → 0 < b t → ∀ (y : ℤ) (r : ℕ), a * (t : ℝ) ^ ε * b t ^ 2 ≤ r →
        Moment P (fun ω => flatField N t ω y - boxField N r t y ω) q K ((t : ℝ) ^ (-1 : ℝ)) := by
  obtain ⟨K, t₁, hK, h⟩ := (slabRestriction.{u} 1 (by norm_num) v b A C c t₀ hA hC hc hb _
    flat_osc).2.2 a ε q 1 ha he hq one_pos
  refine ⟨K, t₁, hK, fun Ω _ P _ N hN hT t ht hB y r hr => ?_⟩
  have hs : (t : Time) ≤ 2 * (t : Time) := by
    rw [two_mul]; exact le_self_add
  have p : 0 < b t ^ 2 := by positivity
  have m := (h Ω P N hN hT t ht t hs y (r / b t ^ 2) ((le_div_iff₀ p).2 hr) .path).2
  rw [div_mul_cancel₀ _ p.ne'] at m
  have law : HasLaw (fun ω => ((0 : Profile ℝ), ω)) ((Measure.dirac 0).prod P) P :=
    ⟨measurable_prodMk_left.aemeasurable, (Measure.dirac_prod 0).symm⟩
  have := moment_pull law m
  simpa only [lossAt, flat_run, boxField] using this

/-- The record at the sites of Λ, with silent clocks elsewhere. -/
def fill (Λ : Finset ℤ) (f : Λ → Time → ℕ) : Counts :=
  fun i => if h : i ∈ Λ then f ⟨i, h⟩ else fun _ => 0

lemma fill_meas (Λ : Finset ℤ) : Measurable (fill Λ) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i ∈ Λ
  · simp only [fill, h, dite_true]; exact measurable_pi_apply _
  · simp only [fill, h, dite_false]; exact measurable_const

/-- One measurable function of the clocks at the sites of the box. -/
lemma box_site (r : ℕ) (t : Time) (y : ℤ) : ∃ R : Counts → ℝ, Measurable R ∧
    ∀ (Λ : Finset ℤ), (∀ i, distance i y ≤ r → i ∈ Λ) → ∀ n : Counts, good n →
      R (fill Λ fun i => n i) = boxed 1 .path y r n full t 0 := by
  obtain ⟨R, hR, e⟩ := slabPaths.2.2.2.1 1 (by norm_num) t y r r.cast_nonneg
  refine ⟨fun n => R ((n, full), 0), hR.comp
    ((measurable_id.prodMk measurable_const).prodMk measurable_const), fun Λ hΛ n hn => ?_⟩
  refine (e n full 0 ((fill Λ fun i => n i, full), 0) hn (fun i hi => ⟨?_, fun _ => rfl⟩)
    fun i _ _ => by simp).trans (by simp)
  simp [fill, hΛ i hi]

lemma box_meas (hN : Clocks P N) (r : ℕ) (t : Time) (y : ℤ) :
    AEMeasurable (boxField N r t y) P := by
  obtain ⟨R, hR, e⟩ := box_site r t y
  let Λ := Finset.Icc (y - r) (y + r)
  have hΛ (i : ℤ) (hi : distance i y ≤ r) : i ∈ Λ := by
    have h := abs_le.1 hi
    have a : -(r : ℤ) ≤ i - y := by exact_mod_cast h.1
    have b : i - y ≤ (r : ℤ) := by exact_mod_cast h.2
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  refine ⟨fun ω => R (fill Λ fun i => N ω i), hR.comp ((fill_meas Λ).comp
    (Measurable.of_eval fun i => hN.1.eval)), ?_⟩
  exact (depth_and_good hN).2.mono fun ω hω => (e Λ hΛ _ hω).symm

/-- Differences of confined heights over disjoint sets of sites are independent. -/
lemma box_indep (hN : Clocks P N) {Λ Γ : Finset ℤ} (hd : Disjoint Λ Γ) {y y' z z' : ℤ} {r : ℕ}
    (t : Time) (h1 : ∀ i, distance i y ≤ r → i ∈ Λ) (h2 : ∀ i, distance i y' ≤ r → i ∈ Λ)
    (h3 : ∀ i, distance i z ≤ r → i ∈ Γ) (h4 : ∀ i, distance i z' ≤ r → i ∈ Γ) :
    IndepFun (fun ω => boxField N r t y ω - boxField N r t y' ω)
      (fun ω => boxField N r t z ω - boxField N r t z' ω) P := by
  have h := hN.2.2.1.indepFun_finset Λ Γ hd fun i => hN.1.eval
  choose R hR e using box_site r t
  have mR (Δ : Finset ℤ) (a b : ℤ) : Measurable fun f : Δ → Time → ℕ =>
      R a (fill Δ f) - R b (fill Δ f) :=
    ((hR a).comp (fill_meas Δ)).sub ((hR b).comp (fill_meas Δ))
  refine (h.comp (mR Λ y y') (mR Γ z z')).congr ?_ ?_
  · filter_upwards [(depth_and_good hN).2] with ω hω
    exact congrArg₂ (· - ·) (e y Λ h1 _ hω) (e y' Λ h2 _ hω)
  · filter_upwards [(depth_and_good hN).2] with ω hω
    exact congrArg₂ (· - ·) (e z Γ h3 _ hω) (e z' Γ h4 _ hω)

omit [IsProbabilityMeasure P] in
/-- Independence read through a map that preserves the measure. -/
lemma indep_pull [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {T : Ω' → Ω}
    (hT : HasLaw T P Q) {f g : Ω → ℝ} (mf : AEMeasurable f P) (mg : AEMeasurable g P)
    (h : IndepFun f g P) : IndepFun (fun s => f (T s)) (fun s => g (T s)) Q := by
  have key {β : Type} [MeasurableSpace β] {k : Ω → β} (hk : AEMeasurable k P) :
      AEMeasurable (fun s => k (T s)) Q ∧ Q.map (fun s => k (T s)) = P.map k := by
    have hk' : AEMeasurable k (Q.map T) := by rwa [hT.map_eq]
    refine ⟨hk'.comp_aemeasurable hT.aemeasurable, ?_⟩
    have := AEMeasurable.map_map_of_aemeasurable hk' hT.aemeasurable
    rw [hT.map_eq] at this
    exact this.symm
  refine (indepFun_iff_map_prod_eq_prod_map_map (key mf).1 (key mg).1).2 ?_
  rw [(key mf).2, (key mg).2, ← (indepFun_iff_map_prod_eq_prod_map_map mf mg).1 h]
  exact (key (mf.prodMk mg)).2

end TetrominoDeposition.Sh.Adjacent
