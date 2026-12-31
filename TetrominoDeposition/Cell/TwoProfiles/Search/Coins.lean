/-
Le Chen. Finitely many coins of the infinite sequence, and good clocks under translation.
Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.StepLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell

/-- The first j coins. -/
def firstCoins (j : ℕ) (u : ℕ → ℝ) : Fin j → ℝ := fun i => u i

lemma firstCoins_preserving (j : ℕ) : MeasurePreserving (firstCoins j) coins (coinsFin j) := by
  have hm : Measurable (firstCoins j) := Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)
  refine ⟨hm, ?_⟩
  have hi : iIndepFun (fun (k : ℕ) (u : ℕ → ℝ) => u k) coins :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hf : iIndepFun (fun (i : Fin j) (u : ℕ → ℝ) => u i) coins :=
    hi.precomp (g := fun i : Fin j => (i : ℕ)) Fin.val_injective
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin j => (measurable_pi_apply (i : ℕ)).aemeasurable)).mp hf
  refine h.trans ?_
  congr 1
  funext i
  exact (eval_preserving coinLaw (i : ℕ)).map_eq

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-- The catalogue and the first j coins have the product law of `path_moment`. -/
lemma cat_coins_preserving (hm : MarkedClocks α P N M) (j : ℕ) :
    MeasurePreserving (fun p : Ω × (ℕ → ℝ) => (catOf N M p.1, firstCoins j p.2))
      (P.prod coins) ((catLaw P N M).prod (coinsFin j)) := by
  have : IsProbabilityMeasure (catLaw P N M) := catLaw_prob hm
  have h1 : MeasurePreserving (catOf N M) P (catLaw P N M) := ⟨cat_meas hm, rfl⟩
  exact h1.prod (firstCoins_preserving j)

lemma chain_shift {n : Counts} {s : Time} (d : ℤ) (k : ℕ) (x : ℤ) (w : Set Time)
    (h : chain (shift d n) s k x w) : chain n s k (x + d) w := by
  induction k generalizing x w with
  | zero => trivial
  | succ k ih =>
    obtain ⟨u, hu, j, hj, hr, c, hc, ht⟩ := h
    refine ⟨u, hu, j, hj, ?_, c, hc, ?_⟩
    · have : ring n (x - j + d) u := hr
      rwa [show x + d - j = x - j + d by omega]
    · have := ih _ _ ht
      rwa [show x + d - j + c = x - j + c + d by omega]

lemma good_shift {n : Counts} (hn : good n) (d : ℤ) : good (shift d n) := by
  refine ⟨regular_shift hn.1 d, fun s t hst x => ?_⟩
  obtain ⟨k, hk⟩ := hn.2 s t hst (x + d)
  exact ⟨k, fun h => hk (chain_shift d _ x _ h)⟩

end TetrominoDeposition.Cell.TwoProfiles
