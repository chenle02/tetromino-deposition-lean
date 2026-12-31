/-
Le Chen. The bridge from a path with its used launches (`Return.Uses`, two pieces with
base σ) to ONE `DisjCert.UsedKeys` inside a rounded window, as the two-route form takes it.
Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnTarget

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Return

open DisjCert

variable {n : Counts} {b : Marks} {s σ s' : Time}

/-- On an empty window only the stop is possible. -/
lemma usedKeys_empty {S : Finset Key} {y x q : ℤ} {cs : List ℤ}
    (h : UsedKeys n b s S y ∅ cs x q) : S = ∅ ∧ cs = [] ∧ x = y ∧ q = 0 := by
  cases h with
  | stop none => exact ⟨rfl,rfl,rfl,rfl⟩
  | step hu _ _ _ _ _ => exact absurd hu (notMem_empty _)

/-- Times at which nothing covers the output may be added to the first window. -/
lemma usedKeys_widen {S : Finset Key} {y x q : ℤ} {cs : List ℤ} {W W' : Set Time}
    (h : UsedKeys n b s S y W cs x q) (hW : W ⊆ W')
    (hno : ∀ u ∈ W', u ∉ W → ¬ cover n b y u) : UsedKeys n b s S y W' cs x q := by
  cases h with
  | stop none =>
    refine UsedKeys.stop fun u hu hc => ?_
    by_cases g : u ∈ W
    · exact none u g hc
    · exact hno u hu g hc
  | step hu fire hit last read hS =>
    refine UsedKeys.step (hW hu) fire hit (fun v hv hc => ?_) read hS
    by_cases g : v ∈ W
    · exact last v g hc
    · exact absurd hc (hno v hv g)

/-- Move the base of a route from σ down to s′ and continue it below σ. The
route over W, a window after σ, followed by a route from its last site over
(s′, σ], is one route with base s′; the used launches and the rewards add. -/
theorem usedKeys_rebase {S₁ S₂ : Finset Key} {y z x r p : ℤ} {cs₁ cs₂ : List ℤ} {W : Set Time}
    (hs : s' ≤ σ) (h : UsedKeys n b σ S₁ y W cs₁ z r) (hW : W ⊆ Ioi σ)
    (k : UsedKeys n b s' S₂ z (Ioc s' σ) cs₂ x p) :
    UsedKeys n b s' (S₁ ∪ S₂) y (W ∪ Ioc s' σ) (cs₁ ++ cs₂) x (r + p) := by
  induction h with
  | stop none =>
    rw [Finset.empty_union, List.nil_append, zero_add]
    refine usedKeys_widen k subset_union_right fun u hu hnot => ?_
    rcases hu with g | g
    · exact none u g
    · exact absurd g hnot
  | @step y' w u a g c rest z' q' S hu fire hit last read hS ih =>
    have hu' : σ < u := hW hu
    have tail := ih Ioo_subset_Ioi_self k
    have e : Ioo σ u ∪ Ioc s' σ = Ioo s' u := by
      ext v
      simp only [mem_union, mem_Ioo, mem_Ioc]
      constructor
      · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
        · exact ⟨hs.trans_lt h₁,h₂⟩
        · exact ⟨h₁,h₂.trans_lt hu'⟩
      · rintro ⟨h₁,h₂⟩
        rcases le_or_gt v σ with g' | g'
        · exact Or.inr ⟨h₁,g'⟩
        · exact Or.inl ⟨g',h₂⟩
    rw [e] at tail
    rw [Finset.insert_union, List.cons_append, add_assoc]
    refine UsedKeys.step (Or.inl hu) fire hit (fun v hv hc => ?_) read tail
    rcases hv with g' | g'
    · exact last v g' hc
    · exact g'.2.trans hu'.le

/-- The bridge. A path on the subinterval [σ, τ] with its used launches S,
possibly with a launch at σ, is one route with the same used launches and the
same reward, with a base s′ ≥ c and a window inside (c, τ], where c ≤ σ is the
rounded lower end. If c = σ, no launch is at the time σ; if c < σ, some s′ in
[c, σ) has no launch covering the last site in (s′, σ). -/
theorem uses_one {M : Bits} {c τ : Time} {w : Set Time} {y x q : ℤ} {S : Finset Key}
    (hcσ : c ≤ σ) (hστ : σ ≤ τ) (hw : w ⊆ Icc σ τ) (h : Uses n M σ w y x q S)
    (hgrid : c = σ → ∀ z : ℤ, ¬ cover n (marks M) z σ)
    (hgap : c < σ → ∃ s', c ≤ s' ∧ s' < σ ∧ ∀ u ∈ Ioo s' σ, ¬ cover n (marks M) x u) :
    ∃ (s' : Time) (w' : Set Time) (cs : List ℤ), c ≤ s' ∧ w' ⊆ Ioc c τ ∧
      UsedKeys n (marks M) s' S y w' cs x q := by
  obtain ⟨z,r,p,cs₁,cs₂,S₁,S₂,h₁,h₂,rfl,rfl⟩ := h
  have hW : w ∩ Ioi σ ⊆ Ioi σ := inter_subset_right
  have hWτ : w ∩ Ioi σ ⊆ Ioc c τ := fun u hu => ⟨hcσ.trans_lt hu.2,(hw hu.1).2⟩
  cases h₂ with
  | stop none =>
    refine ⟨σ,w ∩ Ioi σ,cs₁,hcσ,hWτ,?_⟩
    simpa using h₁
  | @step y' w' u a g c' rest z' q' S' hu fire hit last read hS =>
    obtain rfl : u = σ := hu.2
    rw [Ioo_self] at hS
    obtain ⟨rfl,rfl,rfl,rfl⟩ := usedKeys_empty hS
    have hlt : c < u := lt_of_le_of_ne hcσ fun e => hgrid e z ⟨a,g,fire,hit⟩
    obtain ⟨s',hcs,hsσ,hno⟩ := hgap hlt
    have k : UsedKeys n (marks M) s' (insert (a,leftLim (n a) u) ∅) z (Ioc s' u) [c'] (a + c')
        (Graphical.weight g (z - a) c' + 0) :=
      UsedKeys.step ⟨hsσ,le_rfl⟩ fire hit (fun v hv _ => hv.2) read (UsedKeys.stop hno)
    exact ⟨s',w ∩ Ioi u ∪ Ioc s' u,cs₁ ++ [c'],hcs,
      union_subset hWτ fun v hv => ⟨hcs.trans_lt hv.1,hv.2.trans hστ⟩,
      usedKeys_rebase hsσ.le h₁ hW k⟩

end Return

end TetrominoDeposition.Cell
