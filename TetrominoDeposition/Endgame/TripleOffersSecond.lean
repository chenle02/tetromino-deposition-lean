/-
Le Chen. Spatial representation of the three competing normalized offers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleOffersIntegrals

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

open Graphical

namespace Offers

/-- The reachable subset is determined by measurable coordinate flags. -/
lemma measurable_sites_eq (r : ℕ) (I : Finset ℤ) :
    MeasurableSet {w : Row × Profile ℝ | sites r w.1 = I} := by
  have hm (i : ℤ) : MeasurableSet {w : Row × Profile ℝ | i ∈ sites r w.1} := by
    by_cases hi : i ∈ Gaussian.radius r
    · simp only [sites, Finset.mem_filter, hi, true_and]
      have hf : Measurable (fun w : Row × Profile ℝ => (w.1 i).1) :=
        ((measurable_pi_apply i).comp measurable_fst).fst
      exact (measurableSet_singleton true).preimage hf
    · simp [sites, hi]
  simp only [Finset.ext_iff, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ I
  · simpa only [hi, iff_true] using hm i
  · simp only [hi, iff_false]
    exact (hm i).compl

/-- Measurability also holds on empty rows, where the target sets the value to zero. -/
lemma measurable_best (r : ℕ) : Measurable (fun w : Row × Profile ℝ => best r w.1 w.2) := by
  let g (I : Finset ℤ) (w : Row × Profile ℝ) :=
    if h : I.Nonempty then Gaussian.offered I h (fun i => (w.1 i).2) w.2 else 0
  have hg (I) : Measurable (g I) := by
    by_cases h : I.Nonempty
    · simp only [g, dite_eq_left h]
      refine finite_sup h (fun i (w : Row × Profile ℝ) => w.2 i + (w.1 i).2)
        (p := Measurable) (fun _ ha _ hb => ha.sup hb) (fun i _ => ?_)
      exact ((measurable_pi_apply i).comp measurable_snd).add
        ((measurable_pi_apply i).comp measurable_fst).snd
    · simp only [g, dite_eq_right h]
      exact measurable_const
  intro S hS
  have he : (fun w : Row × Profile ℝ => best r w.1 w.2) ⁻¹' S =
      ⋃ I, {w : Row × Profile ℝ | sites r w.1 = I} ∩ (g I ⁻¹' S) := by
    ext w
    simp [best, g]
  rw [he]
  exact MeasurableSet.iUnion fun I => (measurable_sites_eq r I).inter (hg I hS)

lemma measurable_triple (B : ℝ) (r : ℕ) : Measurable (triple B r) := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact (measurable_best r).div_const _
  · exact ((measurable_pi_apply (r : ℤ)).comp measurable_snd).div_const _
  · exact ((measurable_pi_apply (-(r : ℤ))).comp measurable_snd).div_const _

def scaled (B : ℝ) (r : ℕ) (z : Three.Point) (w : Row × Profile ℝ) : ℝ :=
  B * Three.offer z (triple B r w)

/-- The zero option is an offer at the pinned origin. All four sets of
sites may overlap, including when the two endpoints coincide. -/
lemma scaled_offer {U : Finset ℤ} {r : ℕ} {B : ℝ} {a : Row} (hB : 0 < B)
    (hr : Gaussian.radius r ⊆ U) (ha : (sites r a).Nonempty) (z : Three.Point) :
    ∃ F, IsOffer U F ∧ ∀ X : Profile ℝ, X 0 = 0 → scaled B r z (a, X) = F X := by
  have hp : (r : ℤ) ∈ U := hr (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hn : -(r : ℤ) ∈ U := hr (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hbest := (best_isOffer ha hr).add_const (-(B * z 0))
  have hends := (IsOffer.site hp (-(B * z 1))).sup (IsOffer.site hn (-(B * z 2)))
  refine ⟨_, (IsOffer.site (hr (zero_in _)) 0).sup (hbest.sup hends), ?_⟩
  intro X hX
  have hc (v : ℝ) : B * (v / B) = v := by field_simp
  change B * max 0 (max (best r a X / B - z 0)
    (max (X r / B - z 1) (X (-(r : ℤ)) / B - z 2))) = _
  simp only [mul_max_of_nonneg _ _ hB.le, mul_zero, mul_sub, hc, Pi.sup_apply,
    hX, add_zero]
  simp only [sub_eq_add_neg]

lemma scaled_gap {μ ν : Gaussian.Law} {U : Finset ℤ} {C B : ℝ} {r : ℕ} {a : Row}
    (h : AtWindow U μ ν C) (hμ : Pinned μ) (hν : Pinned ν) (hB : 0 < B)
    (hr : Gaussian.radius r ⊆ U) (ha : (sites r a).Nonempty) (z : Three.Point) :
    |(∫ X, scaled B r z (a, X) ∂μ) - (∫ X, scaled B r z (a, X) ∂ν)| ≤ C := by
  obtain ⟨F, hF, he⟩ := scaled_offer hB hr ha z
  have heq {σ : Gaussian.Law} (hp : Pinned σ) :
      (∫ X, scaled B r z (a, X) ∂σ) = ∫ X, F X ∂σ :=
    integral_congr_ae (hp.mono fun X hx => he X hx)
  rw [heq hμ, heq hν]
  exact (h.apply hF).2.2

end Offers

end TetrominoDeposition.Endgame
