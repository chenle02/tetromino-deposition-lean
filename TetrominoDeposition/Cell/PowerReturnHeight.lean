/-
Le Chen. The reward of a path against the flat height. A certificate gives the
flat-height event on its window, and a path that exceeds on a real subinterval of the slab
makes the flat height exceed on a grid window. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnCert
public import TetrominoDeposition.Cell.DropLetters

@[expose] public section
noncomputable section

open Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace Return

open DisjCert

variable {n : Counts} {M : Bits} {s₀ : Time}

/-- Adding back the other launches keeps the score: a certificate for the
threshold z at the output y gives a flat height of at least z there. -/
theorem cert_height (hn : good n) {s t : Time} (hst : s ≤ t) {y z : ℤ} {S : Finset Key}
    (h : Cert n M y s t z S) : (z:ℝ) ≤ FlatScore n M s t y := by
  classical
  obtain ⟨hobs,L,hLS,hord,hz⟩ := h
  obtain ⟨Λ,hΛ,he⟩ := ((eventually_ge_atTop (S.image Prod.fst)).and
    (Competition.eventually_flow hn hst y)).exists
  obtain ⟨J,hJ,-⟩ := Competition.schedule_exists hn.1 s t Λ
  have hLJ : L = J.filter fun k => decide (k ∈ S) := by
    have e : L.reverse = (J.filter fun k => decide (k ∈ S)).reverse := by
      refine time_lt_unique (stamp n t) (List.pairwise_reverse.2 hord)
        (List.pairwise_reverse.2 (hJ.2.filter _)) fun k => ?_
      rw [List.mem_reverse, List.mem_reverse, List.mem_filter, decide_eq_true_eq, hLS, hJ.1]
      exact ⟨fun hk => ⟨⟨hΛ (Finset.mem_image_of_mem _ hk),hobs k hk⟩,hk⟩,fun hk => hk.2⟩
    exact List.reverse_injective e
  have hsub : (Competition.letters M L).Sublist (Competition.letters M J) := by
    rw [hLJ]; exact List.filter_sublist.map _
  have g := Competition.subword_row hsub (initialLine 0) y
  rw [hJ.flow_eq hn, ← he M] at g
  exact hz.trans g

/-- One path of clause 3 makes the flat height exceed on a grid window of the
slab: over the rounded duration it earns v times that duration plus g − 2 v. -/
theorem exceeds_height (hT : TwoRouteDisjointCert) (hn : good n)
    (hq : ∀ (j : ℕ) (z : ℤ), ¬ cover n (marks M) z (s₀ + (j : Time))) {v W g : ℝ} (hv : 0 ≤ v)
    {L : ℕ} {i : ℤ} (h : Exceeds n M v s₀ (L : Time) i W g) :
    ∃ (y : ℤ) (a b : ℕ), |(y:ℝ) - i| ≤ W ∧ a ≤ b ∧ b ≤ L ∧
      v * ((b - a : ℕ) : ℝ) + (g - 2*v) ≤ FlatScore n M (s₀ + (a : Time)) (s₀ + (b : Time)) y := by
  obtain ⟨y,σ,τ,w,x,q,V,hy,hs,hστ,hτ,hw,hV,hr⟩ := h
  obtain ⟨S,u⟩ := segment_uses hV
  obtain ⟨T,hc⟩ := single_cert hT hn hq hs hστ hw.2 u le_rfl
  have hab := gridLo_le_gridHi hs hστ
  refine ⟨y,gridLo s₀ σ,gridHi s₀ τ,hy,hab,gridHi_le hτ,(grid_reward hv hs hστ hr).trans ?_⟩
  exact cert_height hn (by gcongr) hc

/-- Two paths of clause 2 give disjoint certificates on two grid windows of the
slab, each at an integer threshold of at least v times the rounded duration
plus g − 2 v. -/
theorem twice_cert (hT : TwoRouteDisjointCert) (hn : good n)
    (hq : ∀ (j : ℕ) (z : ℤ), ¬ cover n (marks M) z (s₀ + (j : Time))) {v W g : ℝ} (hv : 0 ≤ v)
    {L : ℕ} {i : ℤ} (h : ExceedsTwice n M v s₀ (L : Time) i W g) :
    ∃ (y₁ y₂ : ℤ) (a₁ b₁ a₂ b₂ : ℕ), |(y₁:ℝ) - i| ≤ W ∧ |(y₂:ℝ) - i| ≤ W ∧
      a₁ ≤ b₁ ∧ b₁ ≤ L ∧ a₂ ≤ b₂ ∧ b₂ ≤ L ∧ ∃ T₁ T₂ : Finset Key, Disjoint T₁ T₂ ∧
      Cert n M y₁ (s₀ + (a₁ : Time)) (s₀ + (b₁ : Time))
        ⌈v * ((b₁ - a₁ : ℕ) : ℝ) + (g - 2*v)⌉ T₁ ∧
      Cert n M y₂ (s₀ + (a₂ : Time)) (s₀ + (b₂ : Time))
        ⌈v * ((b₂ - a₂ : ℕ) : ℝ) + (g - 2*v)⌉ T₂ := by
  obtain ⟨y₁,y₂,σ₁,τ₁,σ₂,τ₂,w₁,w₂,x₁,q₁,x₂,q₂,S₁,S₂,hd,⟨hy₁,hs₁,h₁,ht₁,hw₁,u₁,hr₁⟩,
    hy₂,hs₂,h₂,ht₂,hw₂,u₂,hr₂⟩ := h
  exact ⟨y₁,y₂,_,_,_,_,hy₁,hy₂,gridLo_le_gridHi hs₁ h₁,gridHi_le ht₁,gridLo_le_gridHi hs₂ h₂,
    gridHi_le ht₂,pair_cert hT hn hq hs₁ hs₂ h₁ h₂ hw₁.2 hw₂.2 u₁ u₂ hd
      (Int.ceil_le.2 (grid_reward hv hs₁ h₁ hr₁)) (Int.ceil_le.2 (grid_reward hv hs₂ h₂ hr₂))⟩

end Return

end TetrominoDeposition.Cell
