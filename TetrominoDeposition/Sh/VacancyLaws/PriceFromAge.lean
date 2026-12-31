/- Le Chen. X1b. Price integration at the two age endpoints, Chapter 20. -/
module

public import TetrominoDeposition.Sh.VacancyLaws.PriceMax
public import TetrominoDeposition.Sh.VacancyLaws.PriceDensity
public import TetrominoDeposition.Exchange.PriceIdentity.PriceTotal

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open MeasureTheory ProbabilityTheory Exchange
open scoped ENNReal NNReal
namespace Prices
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T : Time} {A B : Sources} {n : Counts}

lemma total_ae {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (he : ∫ ω, f ω ∂P = ∫ ω, g ω ∂P) {Φ : ℝ → ℝ≥0∞}
    (hp : ∀ᵐ b : ℝ, 0 ≤ ∫ ω, (max (g ω-b) 0 - max (f ω-b) 0) ∂P ∧
      Φ b = ENNReal.ofReal (∫ ω, (max (g ω-b) 0 - max (f ω-b) 0) ∂P)) :
    let r := ((∫ ω, (g ω)^2 ∂P) - ∫ ω, (f ω)^2 ∂P) / 2
    0 ≤ r ∧ (∫⁻ b, Φ b) = ENNReal.ofReal r := by
  obtain ⟨X,hX,eX⟩ := hf.aestronglyMeasurable.aemeasurable
  obtain ⟨Y,hY,eY⟩ := hg.aestronglyMeasurable.aemeasurable
  have sx := (hf.ae_eq eX).integrable_sq
  have sy := (hg.ae_eq eY).integrable_sq
  have hm := (integral_congr_ae eX).symm.trans (he.trans (integral_congr_ae eY))
  have hΦ : ∀ᵐ b : ℝ, 0 ≤ ∫ ω, (max (Y ω-b) 0 - max (X ω-b) 0) ∂P ∧
      Φ b = ENNReal.ofReal (∫ ω, (max (Y ω-b) 0 - max (X ω-b) 0) ∂P) := by
    filter_upwards [hp] with b h
    have eq : (∫ ω, (max (Y ω-b) 0 - max (X ω-b) 0) ∂P) =
        ∫ ω, (max (g ω-b) 0 - max (f ω-b) 0) ∂P := by
      apply integral_congr_ae
      filter_upwards [eX,eY] with ω hx hy
      simp only [hx,hy]
    rwa [eq]
  have h := PriceIdentity.price_total hX hY sx sy hm hΦ
  dsimp only
  rw [integral_congr_ae (show (fun ω => g ω ^ 2) =ᵐ[P] fun ω => Y ω ^ 2 from eY.pow_const 2),integral_congr_ae (show (fun ω => f ω ^ 2) =ᵐ[P] fun ω => X ω ^ 2 from eX.pow_const 2),
    div_eq_mul_one_div,mul_comm]
  exact h

lemma endpoint_diff (hv : AnchorVacancy) (ht : 0 < T) (hs : Separated A B)
    (hn : good n) (b : ℝ) :
    base (atAge n T A B 0) b - base (atAge n T A B (T:ℝ)) b =
      max (delta n T (left A) B - b) 0 - max (delta n T A B - b) 0 := by
  have h := (hv.2 n hn T ht A B hs).2 b
  simp only [atAge,Real.toNNReal_zero,Real.toNNReal_coe,h.1,h.2,delta]
  generalize maximum n T (left A) = x
  generalize maximum n T B = y
  generalize maximum n T A = z
  simp only [max_def]
  split_ifs <;> linarith

lemma price_density (hv : AnchorVacancy) (hN : Clocks P N)
    (ht : 0 < T) (hs : Separated A B) (ha : AgeLaw P N T A B)
    {F : (Cut × Ω) × ℝ → ℝ≥0∞} (hf : Reads N T A B F) :
    ∀ᵐ b : ℝ, let L := ∫ ω, (max (delta (N ω) T (left A) B - b) 0 -
        max (delta (N ω) T A B - b) 0) ∂P
      0 ≤ L ∧ (∫⁻ z, F (z,b) ∂(cuts 1 T).prod P) = ENNReal.ofReal L := by
  have ht' : 0 ≤ (T:ℝ) := T.coe_nonneg
  filter_upwards [ha.2.2.2.2.1.1,ha.2.2.2.2.2.1] with b hi he
  obtain ⟨h₁,h₂⟩ := he 0 T le_rfl ht' le_rfl
  have eq := h₁.trans h₂
  unfold meanBase at eq
  rw [← integral_sub ((ha.1 _ ⟨le_rfl,ht'⟩).1 b) ((ha.1 _ ⟨ht',le_rfl⟩).1 b)] at eq
  have eq' : (∫ ω, (max (delta (N ω) T (left A) B - b) 0 -
      max (delta (N ω) T A B - b) 0) ∂P) = Vacancy.integralOn P N T A B gainSum 0 T b := by
    refine Eq.trans (integral_congr_ae ?_) eq
    exact (Cell.search_event hN).mono fun _ hn => (endpoint_diff hv ht hs hn.1 b).symm
  dsimp only
  rw [eq']
  exact ⟨integral_nonneg fun _ => integral_nonneg fun _ => tsum_nonneg fun _ =>
    gain_nn _ _ _,price_fiber hN hv ht hs hf b hi⟩

end Prices
open Prices MeasureTheory Exchange
open scoped ENNReal
universe u

theorem priceFromAge : PriceFromAge.{u} := by
  intro hv hq Ω _ P _ N hN T ht A B hs hj ha
  have hm := max_lp hq hN T
  have h₁ := (hm A).sub (hm B)
  have h₂ := (hm (left A)).sub (hm B)
  have hi (D) := (hm D).integrable (by norm_num)
  have he : (∫ ω, delta (N ω) T (left A) B ∂P) = ∫ ω, delta (N ω) T A B ∂P := by
    unfold delta
    rw [integral_sub (hi _) (hi _),integral_sub (hi _) (hi _),max_mean hq hN T A]
  obtain ⟨F,hf⟩ := reader hN hj
  obtain ⟨hn,heq⟩ := total_ae h₁ h₂ he.symm
    (Φ := fun b => ∫⁻ z, F (z,b) ∂(cuts 1 T).prod P) (price_density hv hN ht hs ha hf)
  obtain ⟨hf',hp,h⟩ := read_price hN hv ht hs hf
  have hc := h.trans heq
  let f := fun z : Cut × Ω => X (N z.2) T A B z.1
  have hi' : Integrable f ((cuts 1 T).prod P) :=
    ⟨hf',(hasFiniteIntegral_iff_ofReal hp).mpr (hc.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨h₁,h₂,he,hi',?_⟩
  exact (integral_prod f hi').symm.trans ((integral_eq_lintegral_of_nonneg_ae hp hf').trans
    ((congrArg ENNReal.toReal hc).trans (ENNReal.toReal_ofReal hn)))

end TetrominoDeposition.Sh.Vacancy
