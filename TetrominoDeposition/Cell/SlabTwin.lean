/-
Le Chen. Returns and the two exclusions of one slab depend only on the launches near its
centre. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabCarry
public import TetrominoDeposition.Cell.PowerReturnBridge
public import TetrominoDeposition.Cell.PowerReturnTarget

@[expose] public section

open Function Set

namespace TetrominoDeposition.Cell

open Graphical DisjCert Return

namespace Slab

variable {n n' : Counts} {b b' : Marks} {M M' : Bits} {s₀ s t : Time}

lemma used_of_route {y x q : ℤ} {cs : List ℤ} {w : Set Time} (h : Route n b s y w cs x q) :
    ∃ S, UsedKeys n b s S y w cs x q := by
  induction h with
  | stop none => exact ⟨∅,.stop none⟩
  | step hu fire hit last read _ ih =>
    obtain ⟨S,hS⟩ := ih
    exact ⟨_,.step hu fire hit last read hS⟩

lemma route_of_used {S : Finset Key} {y x q : ℤ} {cs : List ℤ} {w : Set Time}
    (h : UsedKeys n b s S y w cs x q) : Route n b s y w cs x q := by
  induction h with
  | stop none => exact .stop none
  | step hu fire hit last read _ ih => exact .step hu fire hit last read ih

lemma uses_of_segment {σ : Time} {w : Set Time} {y x q : ℤ} {V : Set ℤ}
    (h : Ring.Box.segment n M σ w y x q V) : ∃ S, Uses n M σ w y x q S := by
  classical
  obtain ⟨z,r,p,U,V',⟨cs₁,h₁,-⟩,⟨cs₂,h₂,-⟩,hq,-⟩ := h
  obtain ⟨S₁,g₁⟩ := used_of_route h₁
  obtain ⟨S₂,g₂⟩ := used_of_route h₂
  exact ⟨S₁ ∪ S₂,z,r,p,cs₁,cs₂,S₁,S₂,g₁,g₂,hq,rfl⟩

lemma segment_of_uses {σ : Time} {w : Set Time} {y x q : ℤ} {S : Finset Key}
    (h : Uses n M σ w y x q S) : ∃ V, Ring.Box.segment n M σ w y x q V := by
  obtain ⟨z,r,p,cs₁,cs₂,S₁,S₂,g₁,g₂,hq,-⟩ := h
  exact ⟨_,z,r,p,_,_,⟨cs₁,route_of_used g₁,rfl⟩,⟨cs₂,route_of_used g₂,rfl⟩,hq,rfl⟩

/-- Two fields with the same launches near i in the slab (s₀, t], none at s₀,
where a search from within w of i has depth below k. -/
structure Twin (n n' : Counts) (M M' : Bits) (s₀ t : Time) (i : ℤ) (w k : ℕ) : Prop where
  bottom : ∀ a, ¬ ring n a s₀
  bottom' : ∀ a, ¬ ring n' a s₀
  depth : ∀ y : ℤ, |y - i| ≤ w → ¬ chain n s₀ k y (Ioc s₀ t)
  alike : Alike n n' (marks M) (marks M') i (w + 4*k) (Ioc s₀ t)

variable {i : ℤ} {w k : ℕ}

lemma no_cover (h : ∀ a, ¬ ring n a s) (x : ℤ) : ¬ cover n b x s :=
  fun ⟨a,_,hf,_⟩ => h a hf.1

/-- The launches used by a path of one field, as sites and times, are used by
the same path of the other. -/
theorem uses_carry (H : Twin n n' M M' s₀ t i w k) {σ τ : Time} {W : Set Time} {y x q : ℤ}
    {S : Finset Key} (hy : |y - i| ≤ w) (hσ : s₀ ≤ σ) (hτ : τ ≤ t) (hW : W ⊆ Icc σ τ)
    (h : Uses n M σ W y x q S) :
    ∃ Z : Finset (ℤ × Time), S = Z.image (launchKey n) ∧
      (∀ p ∈ Z, ∃ g, fires n (marks M) p.1 p.2 g ∧ fires n' (marks M') p.1 p.2 g) ∧
      Uses n' M' σ W y x q (Z.image (launchKey n')) := by
  classical
  obtain ⟨z,r,p,cs₁,cs₂,S₁,S₂,h₁,h₂,hq,rfl⟩ := h
  have ay : Alike n n' (marks M) (marks M') y (4*k) (Ioc s₀ t) :=
    H.alike.mono (by linarith) Subset.rfl
  obtain ⟨Z₁,k',e₁,f₁,g₁,hk,hv⟩ := used_carry (s₀ := s₀) (t := t) h₁ hσ inter_subset_right
    (show W ∩ Ioi σ ⊆ Ioc s₀ t from fun v hv => ⟨hσ.trans_lt hv.2,(hW hv.1).2.trans hτ⟩)
    Subset.rfl (H.depth y hy) ay
  cases h₂ with
  | stop none =>
    refine ⟨Z₁,by simp [e₁],f₁,_,r,0,cs₁,[],Z₁.image (launchKey n'),∅,g₁,
      .stop fun u hu hc => ?_,hq,(Finset.union_empty _).symm⟩
    obtain rfl : u = σ := hu.2
    rcases hσ.eq_or_lt with e | hlt
    · subst e; exact no_cover H.bottom' _ hc
    · have hu' : u ∈ Ioc s₀ t := ⟨hlt,(hW hu.1).2.trans hτ⟩
      have k0 : 1 ≤ k' := Nat.one_le_iff_ne_zero.2 fun g => hv u hu' le_rfl (by rw [g]; trivial)
      exact none u hu ((ay.cover (by omega) hu').2 hc)
  | @step _ _ u a g c rest _ z' S' hu fire hit last read hS =>
    obtain rfl : u = σ := hu.2
    rw [Ioo_self] at hS
    obtain ⟨rfl,rfl,rfl,rfl⟩ := usedKeys_empty hS
    rcases hσ.eq_or_lt with e | hlt
    · subst e; exact absurd fire.1 (H.bottom a)
    have hu' : u ∈ Ioc s₀ t := ⟨hlt,(hW hu.1).2.trans hτ⟩
    have k0 : 1 ≤ k' := Nat.one_le_iff_ne_zero.2 fun g => hv u hu' le_rfl (by rw [g]; trivial)
    have hj := Finset.mem_Icc.1 (footprint_range g _ hit)
    have near : |a - y| ≤ 4*k := by
      have e : |a - z| ≤ 3 := abs_le.2 (by omega)
      have := abs_sub_le a z y
      omega
    have fire' := (ay a near u hu' g).1 fire
    refine ⟨Z₁ ∪ {(a,u)},?_,?_,z,r,_,cs₁,[c],Z₁.image (launchKey n'),(insert (a,leftLim (n' a) u) ∅),g₁,
      .step hu fire' hit (fun v hv _ => (show v = u from hv.2).le) read
        (.stop (by simp)),hq,?_⟩
    · rw [Finset.image_union, ← e₁]; rfl
    · intro p hp
      rcases Finset.mem_union.1 hp with hp | hp
      · exact f₁ p hp
      · rw [Finset.mem_singleton.1 hp]; exact ⟨g,fire,fire'⟩
    · rw [Finset.image_union]; rfl

lemma near_of {y : ℤ} (h : |(y:ℝ) - i| ≤ (w:ℝ)) : |y - i| ≤ (w:ℤ) := by exact_mod_cast h

theorem exceeds_carry {ℓ : Time} (H : Twin n n' M M' s₀ (s₀ + ℓ) i w k) {v g : ℝ}
    (h : Exceeds n M v s₀ ℓ i w g) : Exceeds n' M' v s₀ ℓ i w g := by
  obtain ⟨y,σ,τ,W,x,q,V,hy,h₁,h₂,h₃,hW,hs,hq⟩ := h
  obtain ⟨S,hS⟩ := uses_of_segment hs
  obtain ⟨Z,-,-,hZ⟩ := uses_carry H (near_of hy) h₁ h₃ hW.2 hS
  obtain ⟨V',hV'⟩ := segment_of_uses hZ
  exact ⟨y,σ,τ,W,x,q,V',hy,h₁,h₂,h₃,hW,hV',hq⟩

theorem twice_carry (hn' : ∀ a, Monotone (n' a)) {ℓ : Time} (H : Twin n n' M M' s₀ (s₀ + ℓ) i w k)
    {v g : ℝ} (h : ExceedsTwice n M v s₀ ℓ i w g) : ExceedsTwice n' M' v s₀ ℓ i w g := by
  obtain ⟨y₁,y₂,σ₁,τ₁,σ₂,τ₂,w₁,w₂,x₁,q₁,x₂,q₂,S₁,S₂,hd,
    ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩,⟨c₁,c₂,c₃,c₄,c₅,c₆,c₇⟩⟩ := h
  obtain ⟨Z₁,rfl,f₁,g₁⟩ := uses_carry H (near_of a₁) a₂ a₄ a₅.2 a₆
  obtain ⟨Z₂,rfl,f₂,g₂⟩ := uses_carry H (near_of c₁) c₂ c₄ c₅.2 c₆
  exact ⟨y₁,y₂,σ₁,τ₁,σ₂,τ₂,w₁,w₂,x₁,q₁,x₂,q₂,_,_,carry_disjoint hn' f₁ f₂ hd,
    ⟨a₁,a₂,a₃,a₄,a₅,g₁,a₇⟩,⟨c₁,c₂,c₃,c₄,c₅,g₂,c₇⟩⟩

theorem returns_carry {ℓ : Time} (H : Twin n n' M M' s₀ (s₀ + ℓ) i w k) {r : ℝ} {q : ℤ}
    (h : Returns n M s₀ ℓ i r q) : Returns n' M' s₀ ℓ i r q := by
  obtain ⟨V,⟨z,p₁,p₂,U,V',⟨cs₁,h₁,hU⟩,⟨cs₂,h₂,hV'⟩,hq,hVe⟩,hV⟩ := h
  obtain ⟨S,hS⟩ := used_of_route h₁
  have hi : |i - i| ≤ (w:ℤ) := by simp
  obtain ⟨Z,-,-,-,g₁,-,-⟩ := used_carry (s₀ := s₀) (t := s₀ + ℓ) hS le_rfl inter_subset_right
    inter_subset_left Subset.rfl (H.depth i hi) (H.alike.mono (by rw [sub_self, abs_zero]; linarith)
      Subset.rfl)
  have e : Ioc s₀ (s₀ + ℓ) ∩ {s₀} = ∅ := by
    ext u; simp only [mem_inter_iff, mem_Ioc, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨h,rfl⟩; exact lt_irrefl _ h.1
  refine ⟨V,⟨z,p₁,p₂,U,V',⟨cs₁,route_of_used g₁,hU⟩,⟨cs₂,?_,hV'⟩,hq,hVe⟩,hV⟩
  rw [e] at h₂ ⊢
  cases h₂ with
  | stop _ => exact .stop (by simp)
  | step hu => exact absurd hu (notMem_empty _)

end Slab

end TetrominoDeposition.Cell
