/-
Le Chen. The gradient difference of the two profiles is stationary in space. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Means
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Graphical.Space
public import TetrominoDeposition.Ages.Stationary
public import Mathlib.Probability.IdentDistrib

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell Endgame

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {σ : Measure (Profile ℝ)} [IsProbabilityMeasure σ] {n : Counts} {i : ℤ}

/-- Adding a constant to the initial profile adds it to the height. -/
lemma flow_add_const (hn : good n) (b : Marks) (X : Profile ℝ) (c : ℝ) (t : Time) (i : ℤ) :
    flow realStep n b 0 (fun y => X y + c) t i = flow realStep n b 0 X t i + c := by
  have h1 := profile_max (b := b) (s := 0) (t := t) (y := i) hn (fun y => X y + c)
  have h2 := profile_max (b := b) (s := 0) (t := t) (y := i) hn X
  have he : Cell.offer (fun y => X y + c) '' routes n b 0 t i =
      (· + c) '' (Cell.offer X '' routes n b 0 t i) := by
    rw [Set.image_image]
    congr 1
    funext p
    simp only [Cell.offer]
    ring
  rw [he] at h1
  exact h1.unique ((monotone_id.add_const c).map_isGreatest h2)

lemma height_shift (hn : good n) (b : Bits) (d : ℤ) (t : Time) (X : Profile ℝ) (k : ℤ) :
    height (shift d n) (b ∘ bitShift d) t k (shift d X) = height n b t (k+d) X := by
  simp only [height]
  rw [show marks (b ∘ bitShift d) = shiftMarks d (marks b) from rfl,
    translate_flow reads_real hn]
  rfl

/-- The gradient difference at i, as a function of clocks and profile. -/
def incr (t : Time) (i : ℤ) (q : (Counts × Bits) × Profile ℝ) : ℝ :=
  (height q.1.1 q.1.2 t (i+1) q.2 - height q.1.1 q.1.2 t i q.2) -
    (height q.1.1 q.1.2 t (i+1) 0 - height q.1.1 q.1.2 t i 0)

lemma incr_meas (t : Time) (i : ℤ) : Measurable (incr t i) := by
  have hz : ∀ k : ℤ, Measurable
      (fun q : (Counts × Bits) × Profile ℝ => height q.1.1 q.1.2 t k 0) := fun k =>
    (height_meas t k).comp (measurable_fst.prodMk (measurable_const (a := (0 : Profile ℝ))))
  exact ((height_meas t (i+1)).sub (height_meas t i)).sub ((hz (i+1)).sub (hz i))

/-- Translating the clocks and repinning the translated profile moves the
gradient difference from i to 0. -/
lemma incr_translate (hn : good n) (hs : good (shift i n)) (b : Bits) (t : Time) (X : Profile ℝ) :
    incr t i ((n, b), X) =
      incr t 0 ((shift i n, b ∘ bitShift i), Ages.repin (shift i X)) := by
  have hr : Ages.repin (shift i X) = fun y => shift i X y + -(shift i X 0) := by
    funext y; simp [Ages.repin, sub_eq_add_neg]
  have hk : ∀ k : ℤ, height (shift i n) (b ∘ bitShift i) t k (Ages.repin (shift i X)) =
      height n b t (k+i) X + -(shift i X 0) := by
    intro k
    rw [hr, ← height_shift hn b i t X k]
    exact flow_add_const (n := shift i n) hs _ _ _ _ _
  have hf : ∀ k : ℤ, height (shift i n) (b ∘ bitShift i) t k 0 = height n b t (k+i) 0 := by
    intro k; exact height_shift hn b i t 0 k
  simp only [incr, hk, hf, zero_add]
  rw [show (1:ℤ) + i = i + 1 by ring]
  ring

/-- The law of the gradient difference does not depend on the site. -/
lemma incr_identDistrib (hm : MarkedClocks α P N M)
    (hσ : ∀ i : ℤ, HasLaw (fun X => Ages.repin (shift i X)) σ σ) (t : Time) (i : ℤ) :
    IdentDistrib (fun p : Ω × Profile ℝ => incr t i ((N p.1, M p.1), p.2))
      (fun p : Ω × Profile ℝ => incr t 0 ((N p.1, M p.1), p.2)) (P.prod σ) (P.prod σ) := by
  have hin := input_law (shifted_inputs hm i) hm
  have hin0 : AEMeasurable (fun ω => (N ω, M ω)) P := hin.aemeasurable_snd
  let ini := fun ω => (shift i (N ω), M ω ∘ bitShift i)
  let rs := fun X : Profile ℝ => Ages.repin (shift i X)
  have hT : IdentDistrib (Prod.map ini rs) (Prod.map (fun ω => (N ω, M ω)) id)
      (P.prod σ) (P.prod σ) := by
    refine ⟨hin.aemeasurable_fst.prodMap (hσ i).aemeasurable,
      hin0.prodMap aemeasurable_id, ?_⟩
    rw [← Measure.map_prod_map_of_aemeasurable P σ hin.aemeasurable_fst (hσ i).aemeasurable,
      ← Measure.map_prod_map_of_aemeasurable P σ hin0 aemeasurable_id, hin.map_eq,
      (hσ i).map_eq, Measure.map_id]
  have hc := hT.comp (incr_meas t 0)
  have hgood : ∀ᵐ p ∂P.prod σ, good (N p.1) ∧ good (shift i (N p.1)) :=
    Measure.quasiMeasurePreserving_fst.ae
      ((depth_and_good (P := P) (N := N) hm.1).2.and (depth_and_good (shifted_inputs hm i).1).2)
  refine (IdentDistrib.of_ae_eq ?_ ?_).trans hc
  · exact ((incr_meas t i).comp ((hm.1.1.comp measurable_fst).prodMk
      (hm.2.1.comp measurable_fst) |>.prodMk measurable_snd)).aemeasurable
  · filter_upwards [hgood] with p hp
    exact incr_translate hp.1 hp.2 (M p.1) t p.2

/-- E|Z i| = E|Z 0| on the product of clocks and the stationary law. -/
lemma abs_incr_eq (hm : MarkedClocks α P N M)
    (hσ : ∀ i : ℤ, HasLaw (fun X => Ages.repin (shift i X)) σ σ) (t : Time) (i : ℤ) :
    (∫ p, |incr t i ((N p.1, M p.1), p.2)| ∂P.prod σ) =
      ∫ p, |incr t 0 ((N p.1, M p.1), p.2)| ∂P.prod σ :=
  ((incr_identDistrib hm hσ t i).comp continuous_abs.measurable).integral_eq

end TetrominoDeposition.Cell.TwoProfiles
