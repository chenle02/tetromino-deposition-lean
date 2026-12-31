/-
Le Chen. A box of clocks in a regular region is changed. A path of the new field that beats
the old best score has a portion in the box with at least the same gain, up to a small loss.
So the best scores rise by at most one gain, and far away they do not change. Book, Chapter
15.
-/
module

public import TetrominoDeposition.Cell.SlabReplay
public import TetrominoDeposition.Cell.SlabTwin
public import TetrominoDeposition.Cell.SlabMesh
public import TetrominoDeposition.Cell.SlabTarget
public import TetrominoDeposition.Cell.PowerSegmentStraight

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell.Slab

open Graphical SpatialTest IncrementSupply Traced Return DisjCert

variable {n n' : Counts} {b : Marks} {B B' : Bits}

lemma coe_below {p : ℤ} {P : WithBot ℤ} (h : (p : WithBot ℤ) ≤ P) : ∃ q : ℤ, P = q ∧ p ≤ q := by
  obtain ⟨q,rfl⟩ := WithBot.ne_bot_iff_exists.1 (ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe p) h))
  exact ⟨q,rfl,by exact_mod_cast h⟩

lemma below_rest (hn : good n) {t : Time} {x y p : ℤ}
    (h : (p : WithBot ℤ) ≤ passage n b 0 t x y) : (p:ℝ) ≤ rest n b t y := by
  obtain ⟨q,hq,hpq⟩ := coe_below h
  have g := tilted_bound hn (zero_le (a := t)) hq 0
  rw [rest_eq hn]
  have : (p:ℝ) ≤ q := by exact_mod_cast hpq
  linarith

lemma rest_add (hn : good n) {s t : Time} (hst : s ≤ t) {x y p : ℤ}
    (h : (p : WithBot ℤ) ≤ passage n b s t x y) : rest n b s x + p ≤ rest n b t y := by
  obtain ⟨q,hq,hpq⟩ := coe_below h
  have g := passage_le_flow hn (initialLine 0) hst hq
  rw [rest_eq hn, rest_eq hn]
  have : (p:ℝ) ≤ q := by exact_mod_cast hpq
  linarith

lemma segment_score (hn : good n) {s t : Time} (hst : s ≤ t) {x y q : ℤ} {V : Set ℤ}
    (h : Ring.Box.segment n B s (Ioc s t) y x q V) :
    (q : WithBot ℤ) ≤ passage n (marks B) s t x y := by
  obtain ⟨z,r,p,_,_,⟨cs₁,h₁,-⟩,⟨cs₂,h₂,-⟩,rfl,-⟩ := h
  have e₁ : Ioc s t ∩ Ioi s = Ioc s t := inter_eq_left.2 fun _ h => h.1
  have e₂ : Ioc s t ∩ {s} = ∅ := by
    ext r; simp only [mem_inter_iff, mem_Ioc, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨h,rfl⟩; exact lt_irrefl _ h.1
  rw [e₁] at h₁
  rw [e₂] at h₂
  cases h₂ with
  | stop _ => rw [add_zero]; exact best_weight hn hst ⟨cs₁,h₁⟩
  | step hu => exact absurd hu (notMem_empty _)

/-- The box of the sites within w of x₀ on the times (a, a + ℓ]. -/
def Box (x₀ : ℤ) (w : ℕ) (a ℓ : Time) : Set (ℤ × Time) :=
  {p | |p.1 - x₀| ≤ (w:ℤ) ∧ p.2 ∈ Ioc a (a + ℓ)}

variable {s s₁ R a ℓ : Time} {i x₀ : ℤ} {ρ h C C₃ ε v : ℝ} {w : ℕ}

/-- A site with a path into the box is not far from i. -/
lemma box_near (hn : good n) (hS : Smooth n B s R i ρ h C) (hC : 0 ≤ C) (hRa : s - R ≤ a)
    (hs : s₁ ≤ s) (hx₀ : |(x₀:ℝ) - i| + w + 1 ≤ ρ) {τ : Time} (haτ : a < τ) (hτ : τ ≤ s₁)
    {y₁ z A : ℤ} (hy : |(y₁:ℝ) - x₀| ≤ w)
    (hA : (A : WithBot ℤ) ≤ passage n (marks B) τ s₁ y₁ z) :
    |(z:ℝ) - i| ≤ C * ((s₁:ℝ) - a + h) + |(x₀:ℝ) - i| + w := by
  obtain ⟨q,hq,-⟩ := coe_below hA
  obtain ⟨cs,hcs⟩ := passage_route hn hτ hq
  have t₁ := abs_sub_le (y₁:ℝ) x₀ i
  have h₁ := (hS.2 τ s₁ (hRa.trans haτ.le) hτ hs).2 y₁ z q cs (.inl (by linarith)) hcs
  have h₂ : |(y₁:ℝ) - z| ≤ cs.length := by exact_mod_cast (cell_size hcs).1
  have h₃ : C * ((s₁:ℝ) - τ + h) ≤ C * ((s₁:ℝ) - a + h) := by
    have : (a:ℝ) ≤ τ := by exact_mod_cast haτ.le
    gcongr
  have t₂ := abs_sub_le (z:ℝ) y₁ i
  rw [abs_sub_comm (z:ℝ) y₁] at t₂
  linarith

/-- The portion of a new path: either the path does not beat the old best score,
or it has a portion in the box, on launches that it uses, whose gain accounts for
the excess. -/
theorem portion (hn : good n) (hn' : good n') (hS : Smooth n B s R i ρ h C) (hC : 0 ≤ C)
    (hh : 0 ≤ h) (hRa : s - R ≤ a) (has : a + ℓ ≤ s₁) (hs : s₁ ≤ s)
    (hx₀ : |(x₀:ℝ) - i| + w + 1 ≤ ρ) (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (hcon : ConnectedSlab n B v a ℓ x₀ (w+1) ε C₃)
    (hZ : ∀ p r g, (p,r) ∉ Box x₀ w a ℓ → fires n' (marks B') p r g → fires n (marks B) p r g)
    {S : Finset Key} {z y q : ℤ} {cs : List ℤ}
    (hpath : UsedKeys n' (marks B') 0 S z (Ioc 0 s₁) cs y q) :
    (q:ℝ) ≤ rest n (marks B) s₁ z ∨
    ∃ (σ τ : Time) (y₁ x₂ Q : ℤ) (S₂ : Finset Key), a < σ ∧ σ ≤ τ ∧ τ ≤ a + ℓ ∧
      |(y₁:ℝ) - x₀| ≤ w ∧ |(x₂:ℝ) - x₀| ≤ w + 1 ∧ S₂ ⊆ S ∧
      Uses n' B' σ (Icc σ τ) y₁ x₂ Q S₂ ∧
      (q:ℝ) ≤ rest n (marks B) s₁ z + Q - v * ((τ:ℝ) - σ) + ((1+v)*(ε*ℓ) + (2*w + 1 + h)) ∧
      |(z:ℝ) - i| ≤ C * ((s₁:ℝ) - a + h) + |(x₀:ℝ) - i| + w := by
  rcases three_parts hn hn' hZ zero_le hpath with g |
    ⟨τ,σ,y₁,p,x₂,A,Q,K,S₂,-,hστ,hτ,⟨m₁,m₂⟩,⟨m₃,m₄⟩,hx₂,hsub,hA,huse,hK,rfl⟩
  · exact .inl (below_rest hn g)
  have hy₁ : |(y₁:ℝ) - x₀| ≤ w := by exact_mod_cast m₁
  have hp : |(p:ℝ) - x₀| ≤ w := by exact_mod_cast m₃
  have hx₂' : |(x₂:ℝ) - p| ≤ 1 := by exact_mod_cast hx₂
  have t₁ := abs_sub_le (x₂:ℝ) p x₀
  refine .inr ⟨σ,τ,y₁,x₂,Q,S₂,m₄.1,hστ,m₂.2,hy₁,by linarith,hsub,huse,?_,
    box_near hn hS hC hRa hs hx₀ m₂.1 hτ hy₁ hA⟩
  have r₁ := rest_add hn hτ hA
  have r₂ := below_rest hn hK
  have hℓ : 0 ≤ ε*ℓ := by positivity
  have hστ' : (σ:ℝ) ≤ τ := by exact_mod_cast hστ
  have hw : (0:ℝ) ≤ w := w.cast_nonneg
  have key : (K:ℝ) + v * ((τ:ℝ) - σ) ≤
      rest n (marks B) τ y₁ + ((1+v)*(ε*ℓ) + (2*w + 1 + h)) := by
    by_cases hlong : ε * ℓ ≤ (τ:ℝ) - σ
    · obtain ⟨m,V,hm,-,hge⟩ := hcon x₂ y₁ (by linarith) (by linarith) σ τ m₄.1.le m₂.2 hlong
        (Ioc σ τ) Ioo_subset_Ioc_self Ioc_subset_Icc_self
      have r₃ := rest_add hn hστ (segment_score hn hστ hm)
      have : 0 ≤ v*(ε*ℓ) := by positivity
      linarith
    · have r₃ := rest_mono hn (marks B) hστ y₁
      have t₂ := abs_sub_le (y₁:ℝ) x₀ i
      have t₃ := abs_sub_le (x₂:ℝ) x₀ i
      have r₄ := abs_le.1 (hS.1 σ (hRa.trans m₄.1.le) ((hστ.trans hτ).trans hs) y₁ x₂
        (by linarith) (by linarith))
      have t₄ := abs_sub_le (y₁:ℝ) x₀ x₂
      rw [abs_sub_comm (x₀:ℝ) x₂] at t₄
      have : v * ((τ:ℝ) - σ) ≤ v*(ε*ℓ) := mul_le_mul_of_nonneg_left (not_le.1 hlong).le hv
      linarith
  push_cast
  linarith

/-- The best scores rise by at most g and a small loss, if no path of the new
field from the box earns g above speed. -/
theorem rise_le (hn : good n) (hn' : good n') (hS : Smooth n B s R i ρ h C) (hC : 0 ≤ C)
    (hh : 0 ≤ h) (hRa : s - R ≤ a) (has : a + ℓ ≤ s₁) (hs : s₁ ≤ s)
    (hx₀ : |(x₀:ℝ) - i| + w + 1 ≤ ρ) (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (hcon : ConnectedSlab n B v a ℓ x₀ (w+1) ε C₃)
    (hZ : ∀ p r g, (p,r) ∉ Box x₀ w a ℓ → fires n' (marks B') p r g → fires n (marks B) p r g)
    {g : ℝ} (hg : 0 ≤ g) (hno : ¬ Exceeds n' B' v a ℓ x₀ w g) (z : ℤ) :
    rest n' (marks B') s₁ z ≤
      rest n (marks B) s₁ z + g + ((1+v)*(ε*ℓ) + (2*w + 1 + h)) := by
  obtain ⟨y,q,hq,hle⟩ := flat_start (b := marks B') (i := z) hn' (zero_le (a := s₁))
  rw [← rest_eq hn'] at hle
  obtain ⟨cs,hcs⟩ := passage_route hn' zero_le hq
  obtain ⟨S,hS'⟩ := used_of_route hcs
  have loss : 0 ≤ (1+v)*(ε*ℓ) + (2*w + 1 + h) := by positivity
  rcases portion hn hn' hS hC hh hRa has hs hx₀ hv hε hcon hZ hS' with k |
    ⟨σ,τ,y₁,x₂,Q,S₂,k₁,k₂,k₃,k₄,-,-,k₅,k₆,-⟩
  · linarith
  · have : (Q:ℝ) < v * ((τ:ℝ) - σ) + g := by
      by_contra hge
      obtain ⟨V,hV⟩ := segment_of_uses k₅
      exact hno ⟨y₁,σ,τ,Icc σ τ,x₂,Q,V,k₄,k₁.le,k₂,k₃,⟨Ioo_subset_Icc_self,Subset.rfl⟩,hV,
        not_lt.1 hge⟩
    linarith

/-- Far from the box the best scores do not change. -/
theorem far_same (hn : good n) (hn' : good n') (hS : Smooth n B s R i ρ h C) (hC : 0 ≤ C)
    (hh : 0 ≤ h) (hRa : s - R ≤ a) (has : a + ℓ ≤ s₁) (hs : s₁ ≤ s)
    (hx₀ : |(x₀:ℝ) - i| + w + 1 ≤ ρ) (hv : 0 ≤ v) (hε : 0 ≤ ε)
    (hcon : ConnectedSlab n B v a ℓ x₀ (w+1) ε C₃)
    (hZ : ∀ p r g, (p,r) ∉ Box x₀ w a ℓ → (fires n (marks B) p r g ↔ fires n' (marks B') p r g))
    {z : ℤ} (hz : C * ((s₁:ℝ) - a + h) + |(x₀:ℝ) - i| + w < |(z:ℝ) - i|) :
    rest n' (marks B') s₁ z = rest n (marks B) s₁ z := by
  refine le_antisymm ?_ ?_
  · obtain ⟨y,q,hq,hle⟩ := flat_start (b := marks B') (i := z) hn' (zero_le (a := s₁))
    rw [← rest_eq hn'] at hle
    obtain ⟨cs,hcs⟩ := passage_route hn' zero_le hq
    obtain ⟨S,hS'⟩ := used_of_route hcs
    rcases portion hn hn' hS hC hh hRa has hs hx₀ hv hε hcon (fun p r g k => (hZ p r g k).2) hS'
      with k | ⟨σ,τ,y₁,x₂,Q,S₂,-,-,-,-,-,-,-,-,k⟩
    · exact hle.trans k
    · exact absurd k (not_le.2 hz)
  · obtain ⟨y,q,hq,hle⟩ := flat_start (b := marks B) (i := z) hn (zero_le (a := s₁))
    rw [← rest_eq hn] at hle
    obtain ⟨cs,hcs⟩ := passage_route hn zero_le hq
    obtain ⟨S,hS'⟩ := used_of_route hcs
    rcases first_new hn' hn (fun p r g k => (hZ p r g k).1) cs zero_le hS' with k |
      ⟨τ,y₁,A,q₁,S₁,cs₁,-,k₂,⟨m₁,m₂⟩,-,k₅,-,-,-⟩
    · exact hle.trans (below_rest hn' k)
    · exact absurd (box_near hn hS hC hRa hs hx₀ m₂.1 k₂ (by exact_mod_cast m₁) k₅) (not_le.2 hz)

/-- On times with no part of the box the scores of paths are the same. -/
lemma same_score (hn : good n) (hn' : good n') {Z : Set (ℤ × Time)}
    (hZ : ∀ p r g, (p,r) ∉ Z → fires n (marks B) p r g → fires n' (marks B') p r g) {σ τ : Time}
    (hστ : σ ≤ τ) (hno : ∀ p r, σ < r → r ≤ τ → (p,r) ∉ Z) {x y q : ℤ}
    (h : passage n (marks B) σ τ x y = (q : WithBot ℤ)) :
    (q : WithBot ℤ) ≤ passage n' (marks B') σ τ x y := by
  obtain ⟨cs,hcs⟩ := passage_route hn hστ h
  obtain ⟨S,hS⟩ := used_of_route hcs
  rcases first_new hn' hn hZ cs hστ hS with k | ⟨τ',y₁,_,_,_,_,k₁,k₂,k₃,-⟩
  · exact k
  · exact absurd k₃ (hno _ _ k₁ k₂)

end TetrominoDeposition.Cell.Slab
