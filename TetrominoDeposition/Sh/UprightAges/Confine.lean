/-
Le Chen. T:sh-order, I16b. The flat bar confined to paths near the output. Book, Chapter
20. The bar's copy of `Adjacent.Confine`.
-/
module

public import TetrominoDeposition.Sh.UprightAges.Slab
public import TetrominoDeposition.Sh.Adjacent.Confine

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set

namespace TetrominoDeposition.Sh.Upright.Age

open Graphical Endgame
open Adjacent (moment_pull flat_osc fill fill_meas)

universe u

/-- The confined copy of the flat bar at y. -/
def boxField {Ω : Type*} (N : Ω → Counts) (r : ℕ) (t : Time) (y : ℤ) (ω : Ω) : ℝ :=
  boxed (3/4) .path y r (N ω) full t 0

/-- W4 for the flat start. The radius needs one small power of the time above b(t)². -/
lemma confined_loss {v : ℝ} {b : ℝ → ℝ} {A C c t₀ : ℝ} (hA : 1 ≤ A) (hC : 0 < C) (hc : 0 < c)
    (hb : SlabScale b A t₀) {a ε q : ℝ} (ha : 0 < a) (he : 0 < ε) (hq : 1 ≤ q) :
    ∃ K t₁ : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N → SlabTails (3/4) v b C c t₀ P N →
      ∀ t : ℕ, t₁ ≤ t → 0 < b t → ∀ (y : ℤ) (r : ℕ), a * (t : ℝ) ^ ε * b t ^ 2 ≤ r →
        Moment P (fun ω => flat N t ω y - boxField N r t y ω) q K ((t : ℝ) ^ (-1 : ℝ)) := by
  obtain ⟨K, t₁, hK, h⟩ := (slabRestriction.{u} (3/4) (by norm_num) v b A C c t₀ hA hC hc hb _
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
  simpa only [lossAt, flat, boxField] using this

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- One measurable function of the clocks at the sites of the box. -/
lemma box_site (r : ℕ) (t : Time) (y : ℤ) : ∃ R : Counts → ℝ, Measurable R ∧
    ∀ (Λ : Finset ℤ), (∀ i, distance i y ≤ r → i ∈ Λ) → ∀ n : Counts, good n →
      R (fill Λ fun i => n i) = boxed (3/4) .path y r n full t 0 := by
  obtain ⟨R, hR, e⟩ := slabPaths.2.2.2.1 (3/4) (by norm_num) t y r r.cast_nonneg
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

end TetrominoDeposition.Sh.Upright.Age
