/-
Le Chen. F12d, step D: from paths on real subintervals to the certificates of the
disjoint-launch statement, on the rounded windows. Two paths with disjoint used launches give
the event on the left of `PowerDisjoint`; one path gives one certificate. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnQuiet

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Return

open DisjCert

variable {n : Counts} {M : Bits} {s₀ : Time}

/-- A route has a set of used launches. -/
lemma route_keys {b : Marks} {s : Time} {y x q : ℤ} {w : Set Time} {cs : List ℤ}
    (h : Route n b s y w cs x q) : ∃ S : Finset Key, UsedKeys n b s S y w cs x q := by
  induction h with
  | stop none => exact ⟨∅,UsedKeys.stop none⟩
  | step hu fire hit last read _ ih =>
    obtain ⟨S,hS⟩ := ih
    exact ⟨_,UsedKeys.step hu fire hit last read hS⟩

/-- A segment is a path with some set of used launches. -/
lemma segment_uses {σ : Time} {w : Set Time} {y x q : ℤ} {V : Set ℤ}
    (h : Ring.Box.segment n M σ w y x q V) : ∃ S : Finset Key, Uses n M σ w y x q S := by
  obtain ⟨z,r,p,U,W,⟨cs₁,h₁,-⟩,⟨cs₂,h₂,-⟩,hq,-⟩ := h
  obtain ⟨S₁,k₁⟩ := route_keys h₁
  obtain ⟨S₂,k₂⟩ := route_keys h₂
  exact ⟨S₁ ∪ S₂,z,r,p,cs₁,cs₂,S₁,S₂,k₁,k₂,hq,rfl⟩

/-- Two paths on real subintervals of the slab with disjoint used launches
give disjoint certificates on the two rounded windows: the event on the left
of `PowerDisjoint`. -/
theorem pair_cert (hT : TwoRouteDisjointCert) (hn : good n)
    (hq : ∀ (j : ℕ) (z : ℤ), ¬ cover n (marks M) z (s₀ + (j : Time)))
    {σ₁ τ₁ σ₂ τ₂ : Time} (hs₁ : s₀ ≤ σ₁) (hs₂ : s₀ ≤ σ₂) (h₁ : σ₁ ≤ τ₁) (h₂ : σ₂ ≤ τ₂)
    {w₁ w₂ : Set Time} (hw₁ : w₁ ⊆ Icc σ₁ τ₁) (hw₂ : w₂ ⊆ Icc σ₂ τ₂)
    {y₁ x₁ q₁ y₂ x₂ q₂ : ℤ} {S₁ S₂ : Finset Key} (u₁ : Uses n M σ₁ w₁ y₁ x₁ q₁ S₁)
    (u₂ : Uses n M σ₂ w₂ y₂ x₂ q₂ S₂) (hd : Disjoint S₁ S₂) {z₁ z₂ : ℤ} (hz₁ : z₁ ≤ q₁)
    (hz₂ : z₂ ≤ q₂) :
    ∃ T₁ T₂ : Finset Key, Disjoint T₁ T₂ ∧
      Cert n M y₁ (s₀ + (gridLo s₀ σ₁ : Time)) (s₀ + (gridHi s₀ τ₁ : Time)) z₁ T₁ ∧
      Cert n M y₂ (s₀ + (gridLo s₀ σ₂ : Time)) (s₀ + (gridHi s₀ τ₂ : Time)) z₂ T₂ := by
  obtain ⟨s₁',w₁',cs₁,a₁,b₁,k₁⟩ := uses_rounded hn.1 hq hs₁ h₁ hw₁ u₁
  obtain ⟨s₂',w₂',cs₂,a₂,b₂,k₂⟩ := uses_rounded hn.1 hq hs₂ h₂ hw₂ u₂
  exact hT n M hn _ s₁' _ _ s₂' _ a₁ a₂ w₁' w₂' b₁ b₂ y₁ x₁ y₂ x₂ cs₁ cs₂ q₁ z₁ q₂ z₂ S₁ S₂
    k₁ k₂ hz₁ hz₂ hd

/-- One path on a real subinterval of the slab gives a certificate on the
rounded window. The second route is the empty one. -/
theorem single_cert (hT : TwoRouteDisjointCert) (hn : good n)
    (hq : ∀ (j : ℕ) (z : ℤ), ¬ cover n (marks M) z (s₀ + (j : Time)))
    {σ τ : Time} (hs : s₀ ≤ σ) (h : σ ≤ τ) {w : Set Time} (hw : w ⊆ Icc σ τ)
    {y x q : ℤ} {S : Finset Key} (u : Uses n M σ w y x q S) {z : ℤ} (hz : z ≤ q) :
    ∃ T : Finset Key,
      Cert n M y (s₀ + (gridLo s₀ σ : Time)) (s₀ + (gridHi s₀ τ : Time)) z T := by
  obtain ⟨s',w',cs,a,b,k⟩ := uses_rounded hn.1 hq hs h hw u
  have k₀ : UsedKeys n (marks M) s₀ ∅ y ∅ [] y 0 :=
    UsedKeys.stop fun u hu => absurd hu (notMem_empty u)
  obtain ⟨T₁,-,-,c₁,-⟩ := hT n M hn _ s' _ s₀ s₀ s₀ a le_rfl w' ∅ b (empty_subset _) y x y y cs []
    q z 0 0 S ∅ k k₀ hz le_rfl (Finset.disjoint_empty_right S)
  exact ⟨T₁,c₁⟩

end Return

end TetrominoDeposition.Cell
