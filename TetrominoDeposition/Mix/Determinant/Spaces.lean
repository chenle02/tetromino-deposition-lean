/-
Le Chen. The two total weights depend on the fraction only. Two diagrams
with one fraction, on any two spaces, map onto one film space with the law kept, and at each
cut the price and the meeting weight are functions of the film. So L:mix-a76, proved on the
space of the clocks, holds on every space. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.DeterminantSupplyTarget
public import TetrominoDeposition.Exchange.PriceIdentitiesParam.SampleFacts
public import TetrominoDeposition.Ages.BandCurvature
public import TetrominoDeposition.Cell.FilmModel
public import TetrominoDeposition.Cell.QuietCut

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Determinant

open Ages (Diagram)
open Exchange
open Graphical (Counts Time ring)
open Cell (Bits marks quiet_at)
open Cell.Chord (Film frames flags tape build_model onto_model)

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- A set of good clocks exists for every horizon function. -/
theorem good_exists (X : Diagram S) (hor : ℕ → ℝ) :
    ∃ good, GoodSetP X.law X.N X.B hor good := by
  have hc : Graphical.Clocks X.law X.N := X.clocks.1
  have q (a : ℤ) (t : Time) := quiet_at X.clocks.1 a t
  have hS : ∀ᵐ ω ∂X.law, Graphical.good (X.N ω) ∧
      (∀ (a : ℤ) (r : ℚ), ¬ ring (X.N ω) a (Real.toNNReal (r : ℝ))) ∧
      (∀ a : ℤ, ¬ ring (X.N ω) a 0) ∧
      ∀ (a : ℤ) (m : ℕ) (r : ℚ), ¬ ring (X.N ω) a (Real.toNNReal (hor m - (r : ℝ))) := by
    filter_upwards [(Graphical.depth_and_good hc).2,
      ae_all_iff.2 fun a => ae_all_iff.2 fun r : ℚ => q a (Real.toNNReal (r : ℝ)),
      ae_all_iff.2 fun a => q a 0,
      ae_all_iff.2 fun a => ae_all_iff.2 fun m : ℕ => ae_all_iff.2 fun r : ℚ =>
        q a (Real.toNNReal (hor m - (r : ℝ)))] with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨D, hd, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hS)
  have key : ∀ ω ∈ Dᶜ, _ := fun ω hω => by_contra fun h => hω (hd h)
  exact ⟨Dᶜ, hm.compl, by rw [ae_iff]; simpa using hz, fun ω h => (key ω h).1,
    fun ω h => (key ω h).2.1, fun ω h => (key ω h).2.2.1, fun ω h => (key ω h).2.2.2⟩

lemma hor_nonneg (X : Diagram S) (ζ : ℝ) (n : ℕ) : 0 ≤ stickyHor X ζ n :=
  div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) X.pos.le

/-- The sample of a diagram is regular. -/
lemma regular (X : Diagram S) (ζ : ℝ) {good : Set S}
    (hG : GoodSetP X.law X.N X.B (stickyHor X ζ) good) (n : ℕ) (l : Ordered.Offers) :
    ((stickyFamily X (stickyHor X ζ) good).sample n l).Regular :=
  D1.regularP X.clocks hG (hor_nonneg X ζ) n l

/-- At a cut, the two means of the weights are the same on both sides of a map that keeps the law
and the clocks. -/
lemma cut_means {X : Diagram S} {Y : Diagram T} (e : Y.α = X.α) (ζ : ℝ) {good : Set S}
    {good' : Set T} (hG : GoodSetP X.law X.N X.B (stickyHor X ζ) good)
    (hG' : GoodSetP Y.law Y.N Y.B (stickyHor Y ζ) good') {f : S → T}
    (hf : MeasurePreserving f X.law Y.law) (hN : ∀ᵐ ω ∂X.law, Y.N (f ω) = X.N ω)
    (hB : ∀ᵐ ω ∂X.law, Y.B (f ω) = X.B ω) (n : ℕ) (l : Ordered.Offers) (o : Cut) :
    ∫ ω, ((stickyFamily X (stickyHor X ζ) good).sample n l).price o ω ∂X.law =
        ∫ ω, ((stickyFamily Y (stickyHor Y ζ) good').sample n l).price o ω ∂Y.law ∧
      ∫ ω, ((stickyFamily X (stickyHor X ζ) good).sample n l).meeting o ω ∂X.law =
        ∫ ω, ((stickyFamily Y (stickyHor Y ζ) good').sample n l).meeting o ω ∂Y.law := by
  have r := regular Y ζ hG' n l
  have eh : stickyHor Y ζ = stickyHor X ζ := by funext m; rw [stickyHor, stickyHor, e]
  have same : ∀ᵐ ω ∂X.law,
      ((stickyFamily X (stickyHor X ζ) good).sample n l).price o ω =
          ((stickyFamily Y (stickyHor Y ζ) good').sample n l).price o (f ω) ∧
        ((stickyFamily X (stickyHor X ζ) good).sample n l).meeting o ω =
          ((stickyFamily Y (stickyHor Y ζ) good').sample n l).meeting o (f ω) := by
    filter_upwards [hG.2.1, hf.quasiMeasurePreserving.ae hG'.2.1, hN, hB] with ω h1 h2 h3 h4
    rw [eh]
    simp only [stickyFamily, priceFamilyP, ite_eq_left h1, ite_eq_left h2, h3, h4, and_self]
  constructor
  · rw [integral_congr_ae (same.mono fun ω h => h.1), ← hf.map_eq]
    exact (integral_map hf.measurable.aemeasurable
      (r.price.comp measurable_prodMk_left).aestronglyMeasurable).symm
  · rw [integral_congr_ae (same.mono fun ω h => h.2), ← hf.map_eq]
    exact (integral_map hf.measurable.aemeasurable
      (r.meeting.comp measurable_prodMk_left).aestronglyMeasurable).symm

/-- Equal means at every cut give equal totals. -/
lemma totals_map {X : Diagram S} {Y : Diagram T} (e : Y.α = X.α) (ζ : ℝ) {good : Set S}
    {good' : Set T} (hG : GoodSetP X.law X.N X.B (stickyHor X ζ) good)
    (hG' : GoodSetP Y.law Y.N Y.B (stickyHor Y ζ) good') {f : S → T}
    (hf : MeasurePreserving f X.law Y.law) (hN : ∀ᵐ ω ∂X.law, Y.N (f ω) = X.N ω)
    (hB : ∀ᵐ ω ∂X.law, Y.B (f ω) = X.B ω) (n : ℕ) (l : Ordered.Offers) :
    priceTotal X (stickyHor X ζ) good n l = priceTotal Y (stickyHor Y ζ) good' n l ∧
      meetTotal X (stickyHor X ζ) good n l = meetTotal Y (stickyHor Y ζ) good' n l := by
  have h := cut_means e ζ hG hG' hf hN hB n l
  have hν : (stickyFamily X (stickyHor X ζ) good).ν n =
      (stickyFamily Y (stickyHor Y ζ) good').ν n := by
    change cuts X.α (stickyHor X ζ n) = cuts Y.α (stickyHor Y ζ n)
    rw [stickyHor, stickyHor, e]
  unfold priceTotal meetTotal
  rw [hν, e]
  simp only [fun o => (h o).1, fun o => (h o).2, and_self]

/-- **The totals depend on the fraction only.** -/
theorem totals_same (X : Diagram S) (Y : Diagram T) (e : Y.α = X.α) (ζ : ℝ) {good : Set S}
    {good' : Set T} (hG : GoodSetP X.law X.N X.B (stickyHor X ζ) good)
    (hG' : GoodSetP Y.law Y.N Y.B (stickyHor Y ζ) good') (n : ℕ) (l : Ordered.Offers) :
    priceTotal X (stickyHor X ζ) good n l = priceTotal Y (stickyHor Y ζ) good' n l ∧
      meetTotal X (stickyHor X ζ) good n l = meetTotal Y (stickyHor Y ζ) good' n l := by
  obtain ⟨ρ, hρ, hc, f, hf, ht⟩ := build_model X.clocks
  let Z : Diagram Film := ⟨X.α, X.pos, ρ, hρ, frames, flags, hc⟩
  obtain ⟨g, hg, hu⟩ := onto_model (e ▸ Y.clocks) hc
  obtain ⟨G, hZ⟩ := good_exists Z (stickyHor Z ζ)
  have fl {a : Film} {c : Counts} {b : Bits} (h : tape a = (c, marks b)) : flags a = b := by
    funext p
    exact congrArg (fun m => (m p).2) (congrArg Prod.snd h)
  have hx := totals_map (X := X) (Y := Z) rfl ζ hG hZ hf (ht.mono fun ω h => congrArg Prod.fst h)
    (ht.mono fun ω h => fl h) n l
  have hy := totals_map (X := Y) (Y := Z) e.symm ζ hG' hZ hg
    (hu.mono fun ω h => congrArg Prod.fst h) (hu.mono fun ω h => fl h) n l
  exact ⟨hx.1.trans hy.1.symm, hx.2.trans hy.2.symm⟩

/-- So does the scale. -/
lemma scale_same (X : Diagram S) (Y : Diagram T) (e : Y.α = X.α) {s A : ℝ} (h : IsScale X s A) :
    IsScale Y s A := by
  unfold IsScale at h ⊢
  rwa [Ages.Diagram.speed_same Y X e]

end TetrominoDeposition.Mix.Determinant
