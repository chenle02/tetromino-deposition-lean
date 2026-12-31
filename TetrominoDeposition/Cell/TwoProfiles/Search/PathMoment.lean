/-
Le Chen. The backward path through j intervals and the exponential moment of its accumulated
sum. Book, Chapter 15: "go back from zero by the rightward choice … Use fresh independent
coins on successive intervals … along either path the displacements and rewards on successive
intervals form independent pairs by translation and fresh clocks."

The path is defined recursively. The outer step reads the earliest window
[0,s] of the catalogue (through `atCut s`), translated to the current site;
the inner steps run on the catalogue resumed at s. The only facts used about
the catalogue law L are the cut law (the stopped part is independent of the
resumed part, which has law L) and translation invariance.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.Routes
public import TetrominoDeposition.Cell.TwoProfiles.Search.Extend
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell

/-- The coin split: the first coin for the outer step, the rest for the inner. -/
abbrev coinSplit (j : ℕ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => ℝ) 0

/-- Position and accumulated sum of the backward path through j windows of
length s, starting at site y, with step map F and summand g. -/
def pathFrom (F : Catalogue × ℝ → ℤ × ℤ) (s : Time) (g : ℤ × ℤ → ℝ) :
    (j : ℕ) → Catalogue → (Fin j → ℝ) → ℤ → ℤ × ℝ
  | 0, _, _, y => (y, 0)
  | j+1, x, u, y =>
    let p := pathFrom F s g j (resumeAt s x) (coinSplit j u).2 y
    let zq := F (shiftCat p.1 x, (coinSplit j u).1)
    (p.1 + zq.1, p.2 + g zq)

/-- The product law of j coins. -/
abbrev coinsFin (j : ℕ) : Measure (Fin j → ℝ) := Measure.pi fun _ => coinLaw

variable {F : Catalogue × ℝ → ℤ × ℤ} {s : Time} {g : ℤ × ℤ → ℝ}

lemma shifted_step_meas (hF : Measurable F) :
    Measurable (fun w : ℤ × (Catalogue × ℝ) => F (shiftCat w.1 w.2.1, w.2.2)) :=
  measurable_from_prod_countable_right fun d =>
    hF.comp (((shiftCat_meas d).comp measurable_fst).prodMk measurable_snd)

lemma path_meas (hF : Measurable F) (j : ℕ) (y : ℤ) :
    Measurable (fun q : Catalogue × (Fin j → ℝ) => pathFrom F s g j q.1 q.2 y) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have hg : Measurable g := measurable_of_countable g
    have hp : Measurable (fun q : Catalogue × (Fin (j+1) → ℝ) =>
        pathFrom F s g j (resumeAt s q.1) (coinSplit j q.2).2 y) :=
      ih.comp (((resume_meas s).comp measurable_fst).prodMk
        ((coinSplit j).measurable.snd.comp measurable_snd))
    have hz : Measurable (fun q : Catalogue × (Fin (j+1) → ℝ) =>
        F (shiftCat (pathFrom F s g j (resumeAt s q.1) (coinSplit j q.2).2 y).1 q.1,
          (coinSplit j q.2).1)) :=
      (shifted_step_meas hF).comp (hp.fst.prodMk (measurable_fst.prodMk
        ((coinSplit j).measurable.fst.comp measurable_snd)))
    exact (hp.fst.add hz.fst).prodMk (hp.snd.add (hg.comp hz))

/-- The step read from the window [0,s] after translation depends on the
catalogue only through its stopped part. -/
lemma step_local (hloc : ∀ x x' θ, atCut s x = atCut s x' → F (x, θ) = F (x', θ))
    (d : ℤ) (x : Catalogue) (θ : ℝ) :
    F (shiftCat d x, θ) = F (shiftCat d (atCut s x), θ) :=
  hloc _ _ θ (by rw [atCut_shiftCat, atCut_shiftCat, atCut_atCut])

/-- One step averaged over its window and coin, at any translation, is the
untranslated step moment. -/
lemma tau_eq (L : Measure Catalogue) [IsProbabilityMeasure L] (hT : ∀ d, L.map (shiftCat d) = L)
    (hF : Measurable F) (hloc : ∀ x x' θ, atCut s x = atCut s x' → F (x, θ) = F (x', θ))
    (h : ℝ → ℝ≥0∞) (hh : Measurable h) (d : ℤ) :
    ∫⁻ c, ∫⁻ θ, h (g (F (shiftCat d c, θ))) ∂coinLaw ∂(L.map (atCut s)) =
      ∫⁻ q, h (g (F q)) ∂(L.prod coinLaw) := by
  have hg : Measurable g := measurable_of_countable g
  have hfd : Measurable (fun z : Catalogue × ℝ => h (g (F (shiftCat d z.1, z.2)))) :=
    hh.comp (hg.comp (hF.comp (((shiftCat_meas d).comp measurable_fst).prodMk measurable_snd)))
  have M2 : Measurable (fun x : Catalogue => ∫⁻ θ, h (g (F (x, θ))) ∂coinLaw) :=
    (hh.comp (hg.comp hF)).lintegral_prod_right'
  rw [lintegral_map (hfd.lintegral_prod_right') (atCut_meas s)]
  have e1 : ∀ x : Catalogue, ∫⁻ θ, h (g (F (shiftCat d (atCut s x), θ))) ∂coinLaw =
      ∫⁻ θ, h (g (F (shiftCat d x, θ))) ∂coinLaw :=
    fun x => lintegral_congr fun θ => by rw [← step_local hloc d x θ]
  rw [lintegral_congr e1]
  have e2 : ∫⁻ x, ∫⁻ θ, h (g (F (shiftCat d x, θ))) ∂coinLaw ∂L =
      ∫⁻ x, ∫⁻ θ, h (g (F (x, θ))) ∂coinLaw ∂(L.map (shiftCat d)) := by
    rw [lintegral_map M2 (shiftCat_meas d)]
  have hm3 : Measurable (fun q : Catalogue × ℝ => h (g (F q))) := hh.comp (hg.comp hF)
  rw [e2, hT d, lintegral_prod _ hm3.aemeasurable]

/-- E exp(Σ) ≤ Rʲ, where R bounds the moment of one step. -/
theorem path_moment (L : Measure Catalogue) [IsProbabilityMeasure L]
    (hL : L.map (cutPair s) = (L.map (atCut s)).prod L) (hT : ∀ d, L.map (shiftCat d) = L)
    (hF : Measurable F) (hloc : ∀ x x' θ, atCut s x = atCut s x' → F (x, θ) = F (x', θ))
    {R : ℝ≥0∞} (hR : ∫⁻ q, ENNReal.ofReal (exp (g (F q))) ∂(L.prod coinLaw) ≤ R) :
    ∀ (j : ℕ) (y : ℤ), ∫⁻ q, ENNReal.ofReal (exp (pathFrom F s g j q.1 q.2 y).2)
      ∂(L.prod (coinsFin j)) ≤ R ^ j := by
  have hg : Measurable g := measurable_of_countable g
  have hE : Measurable (fun r : ℝ => ENNReal.ofReal (exp r)) :=
    ENNReal.measurable_ofReal.comp measurable_exp
  have : IsProbabilityMeasure (L.map (atCut s)) :=
    (Measure.isProbabilityMeasure_map_iff (atCut_meas s).aemeasurable).mpr inferInstance
  intro j
  induction j with
  | zero =>
    intro y
    simp [pathFrom]
  | succ j ih =>
    intro y
    set Lc := L.map (atCut s) with hLc
    -- the outer step and its moment
    let T : Catalogue → ℤ → ℝ → ℝ≥0∞ := fun c d θ =>
      ENNReal.ofReal (exp (g (F (shiftCat d c, θ))))
    let Y : Catalogue → (Fin j → ℝ) → ℤ := fun x u => (pathFrom F s g j x u y).1
    let E : Catalogue → (Fin j → ℝ) → ℝ≥0∞ := fun x u =>
      ENNReal.ofReal (exp (pathFrom F s g j x u y).2)
    have hpm := path_meas (s := s) (g := g) hF j y
    have hTm : Measurable (fun w : Catalogue × ℤ × ℝ => T w.1 w.2.1 w.2.2) :=
      hE.comp (hg.comp ((shifted_step_meas hF).comp
        (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))))
    have hEm : Measurable (fun q : Catalogue × (Fin j → ℝ) => E q.1 q.2) :=
      hE.comp hpm.snd
    have hYm : Measurable (fun q : Catalogue × (Fin j → ℝ) => Y q.1 q.2) := hpm.fst
    -- change of variables: window/rest and coin/coins
    let K : (Catalogue × Catalogue) × (ℝ × (Fin j → ℝ)) → ℝ≥0∞ := fun w =>
      E w.1.2 w.2.2 * T w.1.1 (Y w.1.2 w.2.2) w.2.1
    have hKm : Measurable K := by
      refine (hEm.comp ((measurable_fst.snd).prodMk (measurable_snd.snd))).mul ?_
      exact hTm.comp (measurable_fst.fst.prodMk
        ((hYm.comp ((measurable_fst.snd).prodMk (measurable_snd.snd))).prodMk
          measurable_snd.fst))
    have hcut : MeasurePreserving (cutPair s) L (Lc.prod L) := ⟨cutPair_meas s, hL⟩
    have hcoin : MeasurePreserving (coinSplit j) (coinsFin (j+1))
        (coinLaw.prod (coinsFin j)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (j+1) => coinLaw) 0
    have hΦ := hcut.prod hcoin
    have hpt : ∀ q : Catalogue × (Fin (j+1) → ℝ),
        ENNReal.ofReal (exp (pathFrom F s g (j+1) q.1 q.2 y).2) =
          K (Prod.map (cutPair s) (coinSplit j) q) := by
      intro q
      simp only [pathFrom, K, E, T, Y, Prod.map, cutPair]
      rw [exp_add, ENNReal.ofReal_mul (exp_pos _).le, step_local hloc]
    simp_rw [hpt]
    rw [hΦ.lintegral_comp hKm]
    -- Tonelli
    rw [lintegral_prod _ hKm.aemeasurable]
    have h1 : ∀ a : Catalogue × Catalogue,
        ∫⁻ b, K (a, b) ∂(coinLaw.prod (coinsFin j)) =
          ∫⁻ u, E a.2 u * ∫⁻ θ, T a.1 (Y a.2 u) θ ∂coinLaw ∂(coinsFin j) := by
      intro a
      have hm : Measurable (fun b : ℝ × (Fin j → ℝ) => K (a, b)) :=
        hKm.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hm.aemeasurable,
        lintegral_lintegral_swap (f := fun θ u => K (a, (θ, u))) hm.aemeasurable]
      refine lintegral_congr fun u => ?_
      have hmT : Measurable (fun θ : ℝ => T a.1 (Y a.2 u) θ) :=
        hTm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      simp only [K]
      rw [lintegral_const_mul _ hmT]
    simp_rw [h1]
    -- integrate the window first
    let G : Catalogue → Catalogue → (Fin j → ℝ) → ℝ≥0∞ := fun c x u =>
      E x u * ∫⁻ θ, T c (Y x u) θ ∂coinLaw
    have hGm : Measurable (fun w : (Catalogue × Catalogue) × (Fin j → ℝ) => G w.1.1 w.1.2 w.2) := by
      refine (hEm.comp (measurable_fst.snd.prodMk measurable_snd)).mul ?_
      exact (hTm.comp (measurable_fst.fst.fst.prodMk
        ((hYm.comp (measurable_fst.fst.snd.prodMk measurable_fst.snd)).prodMk
          measurable_snd))).lintegral_prod_right'
    rw [lintegral_prod (fun a : Catalogue × Catalogue =>
        ∫⁻ u, G a.1 a.2 u ∂(coinsFin j))
      ((hGm.lintegral_prod_right').aemeasurable)]
    have hsw : ∫⁻ c, ∫⁻ x, ∫⁻ u, G c x u ∂(coinsFin j) ∂L ∂Lc =
        ∫⁻ x, ∫⁻ u, E x u * (∫⁻ c, ∫⁻ θ, T c (Y x u) θ ∂coinLaw ∂Lc) ∂(coinsFin j) ∂L := by
      rw [lintegral_lintegral_swap (f := fun c x => ∫⁻ u, G c x u ∂(coinsFin j))
        (hGm.lintegral_prod_right').aemeasurable]
      refine lintegral_congr fun x => ?_
      have hm2 : Measurable (fun w : Catalogue × (Fin j → ℝ) => G w.1 x w.2) :=
        hGm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
      rw [lintegral_lintegral_swap (f := fun c u => G c x u) hm2.aemeasurable]
      refine lintegral_congr fun u => ?_
      have hS : Measurable (fun c : Catalogue => ∫⁻ θ, T c (Y x u) θ ∂coinLaw) :=
        (hTm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).lintegral_prod_right'
      simp only [G]
      rw [lintegral_const_mul _ hS]
    rw [hsw]
    have htau : ∀ d : ℤ, ∫⁻ c, ∫⁻ θ, T c d θ ∂coinLaw ∂Lc ≤ R := fun d =>
      (tau_eq L hT hF hloc (fun r => ENNReal.ofReal (exp r)) hE d).le.trans hR
    calc ∫⁻ x, ∫⁻ u, E x u * (∫⁻ c, ∫⁻ θ, T c (Y x u) θ ∂coinLaw ∂Lc) ∂(coinsFin j) ∂L
        ≤ ∫⁻ x, ∫⁻ u, E x u * R ∂(coinsFin j) ∂L :=
          lintegral_mono fun x => lintegral_mono fun u => by gcongr; exact htau _
      _ = R * ∫⁻ q, E q.1 q.2 ∂(L.prod (coinsFin j)) := by
          rw [lintegral_prod _ hEm.aemeasurable, ← lintegral_const_mul _
            (hEm.lintegral_prod_right')]
          refine lintegral_congr fun x => ?_
          have hmu : Measurable (fun u : Fin j → ℝ => E x u) :=
            hEm.comp (measurable_const.prodMk measurable_id)
          rw [lintegral_mul_const _ hmu]
          exact mul_comm _ _
      _ ≤ R * R ^ j := by gcongr; exact ih y
      _ = R ^ (j+1) := by rw [pow_succ, mul_comm]

end TetrominoDeposition.Cell.TwoProfiles
