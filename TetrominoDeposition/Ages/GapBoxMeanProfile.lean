/-
Le Chen. Comparison with the stationary output pinned at the left edge. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapBoxMeanVariation
import TetrominoDeposition.Ages.TransferLayers
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ages.Diagram

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap t : ℝ}

private lemma box_site (X : Diagram Ω) (t : ℝ) {a i : ℤ} {n : ℕ}
    (ha : a ≤ i) (hi : i ≤ a+n) (z : Profile ℝ × Ω) :
    X.score 0 t 0 i z.2 ≤ X.score 0 t 0 a z.2 +
      repin (shift a (repin (X.evolve t z.1 z.2))) (i-a) + X.boxVariation t a n z := by
  have h := X.le_boxVariation t ha hi z
  simp only [repin,shift,sub_add_cancel,zero_add]
  unfold profileDelta repin at h
  linarith only [h]

lemma GapSetup.box_compare (G : X.GapSetup ν cap) (ht : 1 ≤ t) (a : ℤ) (n : ℕ)
    {F E : Finset ℤ} (hF : F.Nonempty) (hE : E.Nonempty)
    (hw : ∀ i ∈ F, a ≤ i ∧ i ≤ a+n ∧ i-a ∈ E) :
    (∫ ω, F.sup' hF (fun i => X.score 0 t 0 i ω) ∂X.law) ≤
      X.mean t 0 + (∫ P, max (E.sup' hE P) 0 ∂ν) + n*(G.D*X.slope 0 (1/8) cap t) := by
  have hν := G.limit.1
  let S (ω : Ω) := F.sup' hF (fun i => X.score 0 t 0 i ω)
  let Y (z : Profile ℝ × Ω) := repin (shift a (repin (X.evolve t z.1 z.2)))
  let R (P : Profile ℝ) := max (E.sup' hE P) 0
  have hy : HasLaw Y ν (ν.prod X.law) :=
    (G.inv.1 a).2.2.comp (G.inv.2 t (zero_le_one.trans ht)).1
  have hr : Integrable R ν := (transfer_sup_integrable (S := fun i (P : Profile ℝ) => P i)
    (fun i => (G.inv.1 i).1) E hE).pos_part
  have hs : Integrable S X.law := transfer_sup_integrable (X.score_integrable G.line 0 t 0) F hF
  have ha := (X.score_integrable G.line 0 t 0 a).comp_snd ν
  have hr' := hy.integrable_comp hr
  have hsum : Integrable (fun z => X.score 0 t 0 a z.2 + (R ∘ Y) z) (ν.prod X.law) :=
    ha.add hr'
  obtain ⟨hv,hv'⟩ := G.box_variation_cost ht a n
  have hle : (∫ z, S z.2 ∂ν.prod X.law) ≤
      ∫ z, X.score 0 t 0 a z.2 + (R ∘ Y) z + X.boxVariation t a n z ∂ν.prod X.law := by
    refine integral_mono (hs.comp_snd ν) (hsum.add hv) fun z => ?_
    apply Finset.sup'_le
    intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := hw i hi
    exact (box_site X t h₁ h₂ z).trans (add_le_add (add_le_add le_rfl
      ((Finset.le_sup' (Y z) h₃).trans (le_max_left _ _))) le_rfl)
  rw [integral_fun_snd S,integral_add hsum hv,integral_add ha hr',
    integral_fun_snd (X.score 0 t 0 a),probReal_univ,one_smul,one_smul,
    (X.score_law G.line 0 t 0 a).integral_eq,hy.integral_comp hr.aestronglyMeasurable] at hle
  exact hle.trans (add_le_add le_rfl hv')

end TetrominoDeposition.Ages.Diagram
