/-
Le Chen. T:sh-order. Joint observations and measurable weights on a fixed clock
record. Book, Chapter 20 (E:sh-contacts-10).
-/
module

public import TetrominoDeposition.Sh.Contacts.Reader
public import TetrominoDeposition.Sh.Contacts.Power

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

/-- Weight at one observation. The factor with exponent zero is one. -/
def weight (n : Counts) (t : Time) (A B : Sources) (a : ℤ) (h : ℝ) (k : ℕ)
    (s : Time) : ℝ≥0∞ :=
  {v | Contact n t v A B a h}.indicator (fun v => earlier n t v A B h ^ k) s

private lemma atPrice_reader (hp : PathMaxima) (hs : ScoreMaxima) (t : Time)
    (A B : Sources) (a : ℤ) (h : ℝ) :
    ∃ f : Counts × Time → ℝ≥0∞, Measurable f ∧
      ∀ n, good n → ∀ s : Time, f (n,s) = atPrice n t A B a h s t := by
  obtain ⟨E,hE,hr⟩ := contact_reader hp hs t A B a h
  let g := fun (z : Counts × Time) (r : ℝ) =>
    (Ioi (z.2 : ℝ)).indicator (fun u => E.indicator (fun _ => (1 : ℝ≥0∞)) (z.1,u)) r
  have mg : Measurable (Function.uncurry g) := by
    have hm : Measurable (fun z : (Counts × Time) × ℝ => (z.1.1,z.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    exact ((measurable_one.indicator hE).comp hm).indicator
      (measurableSet_lt (measurable_coe_nnreal_real.comp measurable_fst.snd) measurable_snd)
  refine ⟨fun z => ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), g z r,
    mg.lintegral_prod_right, fun n hn s => ?_⟩
  dsimp only [g, atPrice]
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_comm, Ioc_inter_Ioi, max_eq_right (NNReal.coe_nonneg s)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun r hrt => ?_
  have he := hr n hn r ⟨lt_of_le_of_lt (NNReal.coe_nonneg s) hrt.1, hrt.2⟩
  by_cases hc : (n,r) ∈ E
  · rw [indicator_of_mem hc, indicator_of_mem (show r ∈ {y : ℝ | Contact n t y.toNNReal A B a h} from he.mp hc)]
  · rw [indicator_of_notMem hc, indicator_of_notMem (show r ∉ {y : ℝ | Contact n t y.toNNReal A B a h} from mt he.mpr hc)]

lemma earlier_reader (hp : PathMaxima) (hs : ScoreMaxima) (t : Time) (A B : Sources)
    (h : ℝ) :
    ∃ f : Counts × Time → ℝ≥0∞, Measurable f ∧
      ∀ n, good n → ∀ s, f (n,s) = earlier n t s A B h := by
  choose f mf hf using fun a => atPrice_reader hp hs t A B a h
  exact ⟨fun z => ∑' a, f a z, Measurable.tsum mf,
    fun n hn s => tsum_congr fun a => hf a n hn s⟩

/-- One jointly measurable function agrees with the weight on every
good record throughout the physical observation window. -/
lemma jointWeight_reader (hp : PathMaxima) (hs : ScoreMaxima) (t : Time) (A B : Sources)
    (a : ℤ) (h : ℝ) (k : ℕ) :
    ∃ f : Counts × ℝ → ℝ≥0∞, Measurable f ∧ ∀ n, good n → ∀ s ∈ Ioc (0 : ℝ) (t : ℝ),
      f (n,s) = weight n t A B a h k s.toNNReal := by
  obtain ⟨E,mE,hE⟩ := contact_reader hp hs t A B a h
  obtain ⟨g,mg,hg⟩ := earlier_reader hp hs t A B h
  have mu : Measurable (fun p : Counts × ℝ => (p.1,p.2.toNNReal)) :=
    measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd)
  refine ⟨E.indicator (fun p => g (p.1,p.2.toNNReal) ^ k),
    ((mg.comp mu).pow_const k).indicator mE, fun n hn s hst => ?_⟩
  have he := hE n hn s hst
  unfold weight
  by_cases hc : (n,s) ∈ E
  · rw [indicator_of_mem hc, indicator_of_mem (show s.toNNReal ∈ {y | Contact n t y A B a h} from he.mp hc), hg n hn]
  · rw [indicator_of_notMem hc, indicator_of_notMem (show s.toNNReal ∉ {y | Contact n t y A B a h} from mt he.mpr hc)]

lemma weight_reader (hp : PathMaxima) (hs : ScoreMaxima) (t : Time) (A B : Sources)
    (a : ℤ) (h : ℝ) (k : ℕ) (s : Time) (hs0 : 0 < s) (hst : s ≤ t) :
    ∃ f : Counts → ℝ≥0∞, Measurable f ∧
      ∀ n, good n → f n = weight n t A B a h k s := by
  obtain ⟨f,mf,hf⟩ := jointWeight_reader hp hs t A B a h k
  refine ⟨fun n => f (n,s), mf.comp (measurable_id.prodMk measurable_const), fun n hn => ?_⟩
  simpa using hf n hn s ⟨hs0,hst⟩

end TetrominoDeposition.Sh.Contacts
