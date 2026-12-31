/-
Le Chen. Proof of the F12c path-certificate consumer targets RouteUsedCert and
TwoRouteDisjointCert. Targets untouched.
-/
module

public import TetrominoDeposition.Cell.PowerDisjointConsumerTarget
public import TetrominoDeposition.Cell.Rule
public import TetrominoDeposition.Graphical.Arrivals

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter TetrominoDeposition TetrominoDeposition.Graphical
open scoped NNReal

namespace TetrominoDeposition.Cell.RouteCertificates
open Competition

/-- For a cell, a step's anchor is the site itself, and one reader bounds the row. -/
lemma step_le (e : Bool) {c : ℤ} (hc : c ∈ readers (cell e)) (a : ℤ) (h : Profile ℝ) :
    ((weight (cell e) 0 c : ℤ) : ℝ) + h (a + c) ≤ readRow (a, e) h a := by
  obtain ⟨-, hr, hw, -⟩ := cell_rule e
  rw [hw c hc]
  rw [hr] at hc
  cases e
  · simp at hc; subst hc; simp [readRow, add_comm]
  · simp at hc
    rcases hc with rfl | rfl | rfl
    · simp [readRow, ← sub_eq_add_neg]
    · simp [readRow, add_comm]
    · simp [readRow]

theorem main {n : Counts} {bm : Bits} (hn : good n) {s₀ s t : Time} (h0 : s₀ ≤ s)
    {S : Finset Key} {y x q : ℤ} {w : Set Time} {cs : List ℤ}
    (hU : DisjCert.UsedKeys n (marks bm) s S y w cs x q) : w ⊆ Ioc s₀ t →
    ∃ L : List Key, (∀ k, k ∈ L ↔ k ∈ S) ∧ L.Pairwise (fun a b => stamp n t b < stamp n t a) ∧
      (∀ k ∈ L, DisjCert.ObsIn n s₀ t k) ∧
      (∀ T, (∀ v ∈ w, v < T) → ∀ k ∈ L, stamp n t k < T) ∧
      (q : ℝ) ≤ ((Competition.letters bm L).foldr readRow (initialLine 0)) y := by
  induction hU with
  | stop none => intro _; exact ⟨[], by simp, by simp, by simp, by simp, by simp [Competition.letters, initialLine]⟩
  | @step x w u a g c rest y z S hu fire hit last read hS ih =>
    intro hw
    have hut := hw hu
    obtain ⟨L, h1, h2, h3, h4, h5⟩ := ih fun v hv =>
      ⟨h0.trans_lt hv.1, hv.2.le.trans hut.2⟩
    obtain ⟨hi, hs⟩ := arrival_of_ring hn.1 fire.1 hut.2
    have hs' : stamp n t (a, leftLim (n a) u) = u := hs
    have hg : cell (bm (a, leftLim (n a) u)) = g := fire.2
    subst hg
    have hxa : x - a = 0 := by
      have := (cell_rule (bm (a, leftLim (n a) u))).1
      rw [this] at hit; simpa using hit
    refine ⟨(a, leftLim (n a) u) :: L, fun k => by simp [h1], ?_, ?_, ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨fun k hk => ?_, h2⟩
      rw [hs']; exact h4 u (fun v hv => hv.2) k hk
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨(hn.1 a).2.1.le_leftLim hut.1, hi⟩
      · exact h3 k hk
    · intro T hT k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · rw [hs']; exact hT u hu
      · exact (h4 u (fun v hv => hv.2) k hk).trans (hT u hu)
    · have hx : x = a := by omega
      subst hx
      rw [sub_self]
      have := step_le _ read x ((Competition.letters bm L).foldr readRow (initialLine 0))
      push_cast
      refine le_trans ?_ this
      linarith

theorem one : RouteUsedCert := by
  intro n bm hn s₀ s t h0 w hw y x cs q z S hU hz
  obtain ⟨L, h1, h2, h3, -, h5⟩ := main hn h0 hU hw
  exact ⟨fun k hk => h3 k ((h1 k).mpr hk), L, h1, h2, (by exact_mod_cast hz : (z:ℝ) ≤ q).trans h5⟩

theorem two (h : RouteUsedCert) : TwoRouteDisjointCert := by
  intro n bm hn c₁ s₁ t₁ c₂ s₂ t₂ h1 h2 w₁ w₂ hw1 hw2 y₁ x₁ y₂ x₂ cs₁ cs₂ q₁ z₁ q₂ z₂ S₁ S₂ hU1 hU2 hz1 hz2 hd
  exact ⟨S₁, S₂, hd, h n bm hn c₁ s₁ t₁ h1 w₁ hw1 y₁ x₁ cs₁ q₁ z₁ S₁ hU1 hz1,
    h n bm hn c₂ s₂ t₂ h2 w₂ hw2 y₂ x₂ cs₂ q₂ z₂ S₂ hU2 hz2⟩

end TetrominoDeposition.Cell.RouteCertificates

namespace TetrominoDeposition.Cell.DisjCert

/-- A `UsedKeys` witness is realized by a `Route` with the same parameters. -/
theorem usedKeys_to_route {n : Counts} {b : Marks} {s : Time} {S : Finset Key}
    {y x q : ℤ} {w : Set Time} {cs : List ℤ}
    (hU : UsedKeys n b s S y w cs x q) : Route n b s y w cs x q := by
  induction hU with
  | stop none => exact Route.stop none
  | step hu fire hit last read hS ih => exact Route.step hu fire hit last read ih

/-- Every `Route` has a finite consumed key set satisfying `UsedKeys`. -/
theorem route_exists_usedKeys {n : Counts} {b : Marks} {s : Time}
    {y x q : ℤ} {w : Set Time} {cs : List ℤ}
    (hr : Route n b s y w cs x q) :
    ∃ S : Finset Key, UsedKeys n b s S y w cs x q := by
  classical
  induction hr with
  | stop none => exact ⟨∅, UsedKeys.stop none⟩
  | @step x w u a g c rest y z hu fire hit last read tail ih =>
      obtain ⟨S, hS⟩ := ih
      exact ⟨insert (a, leftLim (n a) u) S, UsedKeys.step hu fire hit last read hS⟩

end TetrominoDeposition.Cell.DisjCert

namespace TetrominoDeposition.Cell

theorem routeUsedCert : RouteUsedCert := RouteCertificates.one

theorem twoRouteDisjointCert : TwoRouteDisjointCert := RouteCertificates.two RouteCertificates.one

end TetrominoDeposition.Cell
