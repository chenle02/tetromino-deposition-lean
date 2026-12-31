/-
Le Chen. F12c proof basics: fold-to-flow identity from wordDuality, strict time-list sublist
lemma, and pointwise BF1/BF2 on good clocks with s <= t. Target PowerDisjointTarget.lean
untouched.
-/
module

public import TetrominoDeposition.Cell.PowerDisjointTarget
public import TetrominoDeposition.Cell.WordDualityClosure
public import TetrominoDeposition.Cell.DropLetters

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical Competition

namespace DisjCert

/-- The fold over the complete list of launches is the flow of the full line, at a fixed
output, once the finite set of sites is large. This is `wordDuality` alone. -/
theorem fold_flow {n : Counts} (hn : good n) {s t : Time} (hst : s ≤ t) (y : ℤ) :
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ J, Competition.schedule n Λ s t J → ∀ (B : Bits) (h : Profile ℝ),
      (Competition.letters B J).foldr readRow h y = flow realStep n (marks B) s h t y := by
  filter_upwards [(wordDuality.2 n hn s t hst).2 y] with Λ hΛ J hJ B h
  have e1 := wordDuality.1 (Competition.letters B J) y 0 h
  have e2 := hΛ J hJ B h 0
  have e := e1.unique e2
  have e' : (0:ℝ) + (Competition.letters B J).foldr readRow h y = 0 + flow realStep n (marks B) s h t y := by exact_mod_cast e
  simpa using e'

/-- A strictly descending list whose members lie in another one is a sublist of it. -/
lemma sublist_of_pairwise {f : Key → Time} : ∀ {L J : List Key}, L.Pairwise (fun a b => f b < f a) →
    J.Pairwise (fun a b => f b < f a) → (∀ k ∈ L, k ∈ J) → L.Sublist J
  | [], _, _, _, _ => List.nil_sublist _
  | a :: L, [], _, _, h => by simpa using h a (by simp)
  | a :: L, c :: J, hL, hJ, h => by
    rw [List.pairwise_cons] at hL hJ
    by_cases e : a = c
    · subst e
      refine (sublist_of_pairwise hL.2 hJ.2 fun k hk => ?_).cons_cons a
      rcases List.mem_cons.mp (h k (by simp [hk])) with q | q
      · subst q; exact absurd (hL.1 k hk) (lt_irrefl _)
      · exact q
    · have ha : a ∈ J := (List.mem_cons.mp (h a (by simp))).resolve_left e
      refine (sublist_of_pairwise (List.pairwise_cons.mpr hL) hJ.2 fun k hk => ?_).cons c
      rcases List.mem_cons.mp (h k hk) with q | q
      · subst q
        rcases List.mem_cons.mp hk with r | r
        · exact absurd r.symm e
        · exact absurd ((hL.1 k r).trans (hJ.1 a ha)) (lt_irrefl _)
      · exact q

/-- BF1 on good clocks and s <= t: a certificate gives the flat-height event
(monotonicity under added launches via `subword_row`). -/
theorem cert_le_score {n : Counts} (hn : good n) {s t : Time} (hst : s ≤ t) {b : Bits} {y z : ℤ} {S : Finset Key}
    (h : Cert n b y s t z S) : (z:ℝ) ≤ FlatScore n b s t y := by
  obtain ⟨hO, L, hL, hp, hz⟩ := h
  obtain ⟨Λ, hΛ, hS⟩ := ((fold_flow hn hst y).and (eventually_ge_atTop (S.image Prod.fst))).exists
  obtain ⟨J, hJ, _⟩ := ((wordDuality.2 n hn s t hst).1 Λ).2.1
  have sub : L.Sublist J := sublist_of_pairwise hp hJ.2 fun k hk =>
    (hJ.1 k).mpr ⟨hS (Finset.mem_image_of_mem _ ((hL k).mp hk)), hO k ((hL k).mp hk)⟩
  rw [DisjCert.FlatScore, ← hΛ J hJ b]
  exact hz.trans (subword_row (sub.map _) _ y)

/-- BF2 on good clocks and s <= t: all launches of a large box are a certificate. -/
theorem score_exists_cert {n : Counts} (hn : good n) {s t : Time} (hst : s ≤ t) {b : Bits} {y z : ℤ}
    (h : (z:ℝ) ≤ FlatScore n b s t y) : ∃ S, Cert n b y s t z S := by
  classical
  obtain ⟨Λ, hΛ⟩ := (fold_flow hn hst y).exists
  obtain ⟨J, hJ, _⟩ := ((wordDuality.2 n hn s t hst).1 Λ).2.1
  refine ⟨J.toFinset, fun k hk => ((hJ.1 k).mp (List.mem_toFinset.mp hk)).2, J, fun k => List.mem_toFinset.symm, hJ.2, ?_⟩
  exact le_trans h (le_of_eq (hΛ J hJ b (initialLine 0)).symm)

end DisjCert

end TetrominoDeposition.Cell
