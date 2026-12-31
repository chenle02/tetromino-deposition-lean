/-
Le Chen. A step map whose route certificate holds on every good catalogue. Book, Chapter 15.
The choice of Ring.Join.Directions carries a route only almost surely; replacing a failed
certificate by the stay (0, 0) changes nothing almost surely and makes the certificate
deterministic, measurable and local in the window.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.Laws
public import TetrominoDeposition.Cell.Probe

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell

/-- The window (0, s]. -/
abbrev window (s : Time) : Window := ⟨(0, s), zero_le (a := s)⟩

/-- A route from the start zq.1 to 0 over (0,s] with weight at least zq.2. -/
def routeOK (s : Time) (zq : ℤ × ℤ) (x : Catalogue) : Prop := probe (window s) zq.1 0 zq.2 x

open Classical in
/-- The safe step: keep F where its certificate holds, else stay. -/
def safeStep (F : Catalogue × ℝ → ℤ × ℤ) (s : Time) (q : Catalogue × ℝ) : ℤ × ℤ :=
  if routeOK s (F q) q.1 then F q else (0, 0)

variable {F : Catalogue × ℝ → ℤ × ℤ} {s : Time}

lemma routeOK_set_meas (hF : Measurable F) :
    MeasurableSet {q : Catalogue × ℝ | routeOK s (F q) q.1} := by
  have e : {q : Catalogue × ℝ | routeOK s (F q) q.1} =
      ⋃ zq : ℤ × ℤ, F ⁻¹' {zq} ∩ Prod.fst ⁻¹' {x | routeOK s zq x} := by
    ext q; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h => ⟨F q, rfl, h⟩, fun ⟨zq, he, h⟩ => he ▸ h⟩
  rw [e]
  exact MeasurableSet.iUnion fun zq =>
    (hF (measurableSet_singleton zq)).inter (measurable_fst (probe_meas _ _ _ _))

lemma safeStep_meas (hF : Measurable F) : Measurable (safeStep F s) := by
  classical
  exact Measurable.ite (routeOK_set_meas hF) hF measurable_const

/-- The certificate reads only the stopped catalogue. -/
lemma routeOK_local (zq : ℤ × ℤ) {x x' : Catalogue} (h : atCut s x = atCut s x') :
    routeOK s zq x ↔ routeOK s zq x' := by
  obtain ⟨read, -, he⟩ := flow_causal reads_raise (0 : Time) s (0 : ℤ)
  have hx : ∀ m : ℕ, flow raise x.1 x.2 0 (spike zq.1 m) s 0 =
      flow raise x'.1 x'.2 0 (spike zq.1 m) s 0 := fun m => by
    rw [he, he]
    exact congrArg (fun z => read (z, spike zq.1 m)) h
  simp only [routeOK, probe, hx]

lemma safeStep_local (hloc : ∀ x x' θ, atCut s x = atCut s x' → F (x, θ) = F (x', θ)) :
    ∀ x x' θ, atCut s x = atCut s x' → safeStep F s (x, θ) = safeStep F s (x', θ) := by
  intro x x' θ h
  unfold safeStep
  rw [hloc x x' θ h]
  by_cases hc : routeOK s (F (x', θ)) x'
  · rw [ite_eq_left ((routeOK_local _ h).mpr hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h' => hc ((routeOK_local _ h).mp h')), ite_eq_right hc]

/-- On every good catalogue the safe step carries a route certificate. -/
lemma safeStep_route (q : Catalogue × ℝ) (hn : good q.1.1) :
    ∃ a ∈ weightsAt q.1.1 q.1.2 0 s (safeStep F s q).1 0, (safeStep F s q).2 ≤ a := by
  classical
  unfold safeStep
  split_ifs with h
  · exact (probe_iff (w := window s) hn).mp h
  · obtain ⟨a, ha, hw⟩ := optimal_weight hn (zero_le (a := s))
      (ne_bot_of_gt ((WithBot.bot_lt_coe 0).trans_le (passage_stay (b := q.1.2) (y := 0) hn
        (zero_le (a := s)))))
    refine ⟨a, hw, ?_⟩
    have := passage_stay (b := q.1.2) (y := 0) hn (zero_le (a := s))
    rw [ha] at this
    exact_mod_cast this

/-- Where F's own certificate holds, the safe step is F. -/
lemma safeStep_eq (q : Catalogue × ℝ) (hn : good q.1.1)
    (h : (F q).2 ∈ weightsAt q.1.1 q.1.2 0 s (F q).1 0) : safeStep F s q = F q := by
  classical
  have hr : routeOK s (F q) q.1 := by
    show probe (window s) (F q).1 0 (F q).2 (q.1.1, q.1.2)
    exact (probe_iff (w := window s) hn).mpr ⟨_, h, le_rfl⟩
  unfold safeStep
  simp [hr]

end TetrominoDeposition.Cell.TwoProfiles
