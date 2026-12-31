/-
Le Chen. P:sh-chord B1. Independent rows with mark indices reset at each cut. Adapted from
Cell/Edge/Windows and Cell/Edge/BoxClaim. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Events
public import TetrominoDeposition.Sh.MarkReplace.Cross
public import TetrominoDeposition.Cell.Edge.BoxClaim

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open Link.MarkReplace
open Edge (row rev maxSum listOf signedBall listConst)

variable {μ : Measure Mark} {Q : Measure Film} [IsProbabilityMeasure Q]
  {f : Film} {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time} {x y z q : ℤ}

/-- The excerpts of the first k windows of length t. -/
def wins (t : Time) (k : ℕ) (f : Film) : Fin k → Film := fun i => excerpt (cut t i) t f

lemma excerpt_meas (a s : Time) : Measurable (excerpt a s) :=
  (early_meas s).comp (late_meas a)

lemma wins_meas (t : Time) (k : ℕ) : Measurable (wins t k) :=
  Measurable.of_eval fun _ => excerpt_meas _ _

lemma excerpt_zero (t : Time) (f : Film) : excerpt (cut t 0) t f = early t f := by
  simp [excerpt, cut, late_zero]

lemma excerpt_succ (t : Time) (i : ℕ) (f : Film) :
    excerpt (cut t (i + 1)) t f = excerpt (cut t i) t (late t f) := by
  have h : cut t (i + 1) = t + cut t i := by simp only [cut]; push_cast; ring
  simp only [excerpt, late_add, h]

lemma wins_succ (t : Time) (k : ℕ) :
    wins t (k + 1) = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Film) 0).symm ∘
      Prod.map id (wins t k) ∘ separate t := by
  funext f j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [wins, separate, excerpt_zero]
  · simp [wins, separate, excerpt_succ]

/-- The excerpts of successive windows are independent copies of the past law. -/
theorem wins_law (hc : Inputs μ Q frames labels) (t : Time) (k : ℕ) :
    Q.map (wins t k) = Measure.pi fun _ : Fin k => pastLaw Q t := by
  induction k with
  | zero =>
    have h : wins t 0 = fun _ => (fun i => i.elim0 : Fin 0 → Film) :=
      funext fun _ => funext fun i => i.elim0
    rw [h, Measure.map_const, measure_univ, one_smul,
      Measure.pi_of_empty _ (fun i => i.elim0 : Fin 0 → Film)]
  | succ k ih =>
    have hw : MeasurePreserving (wins t k) Q (Measure.pi fun _ : Fin k => pastLaw Q t) :=
      ⟨wins_meas t k, ih⟩
    have he := MeasurePreserving.symm _
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => pastLaw Q t) 0)
    have hp := (MeasurePreserving.id (pastLaw Q t)).prod hw
    rw [wins_succ]
    exact (he.comp (hp.comp (split_film hc t))).map_eq

lemma excerpt_law (hc : Inputs μ Q frames labels) (t : Time) (i : ℕ) :
    Q.map (excerpt (cut t i) t) = pastLaw Q t := by
  have h : excerpt (cut t i) t = early t ∘ late (cut t i) := rfl
  rw [h, ← Measure.map_map (early_meas t) (late_meas _), (late_mp hc _).map_eq]
  rfl

/-- The excerpts of all successive windows are independent. -/
theorem excerpts_indep (hc : Inputs μ Q frames labels) (t : Time) :
    iIndepFun (fun i : ℕ => excerpt (cut t i) t) Q := by
  refine Edge.iIndepFun_nat fun K => ?_
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (excerpt_meas _ _).aemeasurable]
  simp only [excerpt_law hc]
  exact wins_law hc t K

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {g : Ω → Film}

/-- A window functional indexed by the left end of an interval and covariant under rolls has
the same law at every left end and in every window. -/
lemma fam_map (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    {t : Time} {Fm : ℤ → Film → ℝ} (hm : ∀ a, Measurable (Fm a))
    (hroll : ∀ f, readyFilm f → ∀ k a, Fm (a + k) (early t (roll k f)) = Fm a (early t f))
    (a a' : ℤ) (m : ℕ) :
    P.map (fun ω => Fm a' (excerpt (cut t m) t (g ω))) = Q.map (fun f => Fm a (early t f)) := by
  obtain ⟨k, rfl⟩ : ∃ k, a' = a + k := ⟨a' - a, by ring⟩
  have h1 : (fun ω => Fm (a + k) (excerpt (cut t m) t (g ω))) =
      (Fm (a + k) ∘ excerpt (cut t m) t) ∘ g := rfl
  rw [h1, ← Measure.map_map ((hm _).comp (excerpt_meas _ _)) hg.measurable, hg.map_eq,
    ← Measure.map_map (hm _) (excerpt_meas _ _), excerpt_law hc, pastLaw,
    Measure.map_map (hm _) (early_meas t)]
  have hae : (fun f => Fm a (early t f)) =ᵐ[Q] (Fm (a + k) ∘ early t) ∘ roll k :=
    (film_ready hc).mono fun f hf => (hroll f hf k a).symm
  rw [Measure.map_congr hae, ← Measure.map_map ((hm _).comp (early_meas t)) (roll_meas k),
    (roll_mp hc k).map_eq]

lemma integral_fam (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    {t : Time} {Fm : ℤ → Film → ℝ} (hm : ∀ a, Measurable (Fm a))
    (hroll : ∀ f, readyFilm f → ∀ k a, Fm (a + k) (early t (roll k f)) = Fm a (early t f))
    {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (a a' : ℤ) (m : ℕ) :
    ∫ ω, Φ (Fm a' (excerpt (cut t m) t (g ω))) ∂P = ∫ ω, Φ (Fm a (early t (g ω))) ∂P := by
  have hA : ∀ b m', AEMeasurable (fun ω => Fm b (excerpt (cut t m') t (g ω))) P := fun b m' =>
    ((hm b).comp ((excerpt_meas _ _).comp hg.measurable)).aemeasurable
  have e0 : ∀ ω, early t (g ω) = excerpt (cut t 0) t (g ω) := fun ω => (excerpt_zero t (g ω)).symm
  simp only [e0]
  rw [← integral_map (hA a' m) hΦ.aestronglyMeasurable,
    ← integral_map (hA a 0) hΦ.aestronglyMeasurable,
    fam_map hc hg hm hroll a a' m, fam_map hc hg hm hroll a a 0]

/-- Rows built from one functional per row, on the time-reversed windows. -/
def rowOf (g : Ω → Film) (t : Time) (k : ℕ) (H : ℕ → ℤ → Film → ℝ) (i : ℕ) (j : ℤ)
    (ω : Ω) : ℝ :=
  H i j (excerpt (cut t (rev k i)) t (g ω))

lemma rowOf_meas (hg : Measurable g) (t : Time) (k : ℕ) {H : ℕ → ℤ → Film → ℝ}
    (hH : ∀ i j, Measurable (H i j)) (i : ℕ) (j : ℤ) : Measurable (rowOf g t k H i j) :=
  (hH i j).comp ((excerpt_meas _ _).comp hg)

theorem rowOf_indep (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (t : Time) (k : ℕ) {H : ℕ → ℤ → Film → ℝ} (hH : ∀ i j, Measurable (H i j)) :
    iIndepFun (row (rowOf g t k H)) P := by
  have hm : ∀ i, Measurable fun (G : Film) (j : ℤ) => H i j G :=
    fun i => Measurable.of_eval fun j => hH i j
  have h1 := ((excerpts_indep hc t).precomp (Edge.rev_injective k)).comp
    (fun i (G : Film) (j : ℤ) => H i j G) hm
  exact Edge.iIndepFun_pullback hg (fun i => (hm i).comp (excerpt_meas _ _)) h1

end TetrominoDeposition.Sh.ChordEdge.Boxes
