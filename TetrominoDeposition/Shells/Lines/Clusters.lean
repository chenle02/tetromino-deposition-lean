/-
Le Chen. A path cannot collect the savings of two groups. The used launches are numbered
along the path. One i j says that the part from the launch i through the launch j stays near
one line, F i j is its adjusted cost and G k the adjusted cost of the part between the
launches k and k+1. The longest group at the end gives an induction, in place of the sum over
all groups. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Lines.Tracking

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Lines

variable {F : ℕ → ℕ → ℝ} {G : ℕ → ℝ} {One : ℕ → ℕ → Prop} {A M : ℝ} {N : ℕ}

/-- Either the part is near one line, or its adjusted cost is large. -/
theorem one_or_dear (hM : A ≤ M)
    (split : ∀ i k j, i ≤ k → k < j → j ≤ N → F i j = F i k+G k+F (k+1) j)
    (low : ∀ i j, i ≤ j → j ≤ N → One i j → -A ≤ F i j)
    (single : ∀ i ≤ N, One i i)
    (dear : ∀ k j, k < j → j ≤ N → One (k+1) j → ¬ One k j → M ≤ G k) :
    ∀ j ≤ N, ∀ i ≤ j, One i j ∨ M-2*A ≤ F i j := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj i hi
    by_cases h : One i j
    · exact .inl h
    refine .inr ?_
    have hex : ∃ k, One k j := ⟨j,single j hj⟩
    let S := (Finset.range (j+1)).filter fun k => ¬ One k j ∧ i ≤ k
    have hS : S.Nonempty := ⟨i,by simp [S,h,Nat.lt_succ_of_le hi]⟩
    obtain ⟨k,hk,hm⟩ := S.exists_max_image id hS
    obtain ⟨hk₁,hk₂,hk₃⟩ := Finset.mem_filter.mp hk
    have hkj : k < j := by
      refine lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)) ?_
      rintro rfl
      exact hk₂ (single k hj)
    have ho : One (k+1) j := by
      by_contra hn
      have := hm (k+1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),hn,by omega⟩)
      simp at this
    have hg := dear k j hkj hj ho hk₂
    have hl := low (k+1) j hkj hj ho
    rw [split i k j hk₃ hkj hj]
    rcases ih k hkj (hkj.le.trans hj) i hk₃ with h₁ | h₁
    · have := low i k hk₃ (hkj.le.trans hj) h₁
      linarith
    · linarith

/-- With both outside parts bounded below, a cheap path has one group. -/
theorem one_of_cheap (hM : A ≤ M)
    (split : ∀ i k j, i ≤ k → k < j → j ≤ N → F i j = F i k+G k+F (k+1) j)
    (low : ∀ i j, i ≤ j → j ≤ N → One i j → -A ≤ F i j)
    (single : ∀ i ≤ N, One i i)
    (dear : ∀ k j, k < j → j ≤ N → One (k+1) j → ¬ One k j → M ≤ G k)
    {O W g₀ g₁ : ℝ} (h₀ : -O ≤ g₀) (h₁ : -O ≤ g₁) (hW : g₀+F 0 N+g₁ ≤ W)
    (hd : W+2*O+2*A < M) : One 0 N :=
  (one_or_dear hM split low single dear N le_rfl 0 N.zero_le).resolve_right
    fun h => by linarith

/-- In one group each part between two used launches is cheap, and so are the outside
parts. -/
theorem gaps_cheap (split : ∀ i k j, i ≤ k → k < j → j ≤ N → F i j = F i k+G k+F (k+1) j)
    (low : ∀ i j, i ≤ j → j ≤ N → One i j → -A ≤ F i j)
    (mono : ∀ i j, i ≤ j → j ≤ N → One 0 N → One i j) (h : One 0 N)
    {O W g₀ g₁ : ℝ} (h₀ : -O ≤ g₀) (h₁ : -O ≤ g₁) (hW : g₀+F 0 N+g₁ ≤ W) :
    (∀ k < N, G k ≤ W+2*O+2*A) ∧ g₀ ≤ W+O+A ∧ g₁ ≤ W+O+A := by
  have hF := low 0 N N.zero_le le_rfl h
  refine ⟨fun k hk => ?_,by linarith,by linarith⟩
  have hl := low 0 k k.zero_le hk.le (mono 0 k k.zero_le hk.le h)
  have hr := low (k+1) N hk le_rfl (mono (k+1) N hk le_rfl h)
  have := split 0 k N k.zero_le hk le_rfl
  linarith

end TetrominoDeposition.Shells.Lines
