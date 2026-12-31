/-
Le Chen. A light cover or a fractional packing on a finite vertex set. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.FlowSeparate

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Interior

variable {ι σ : Type} [Fintype ι]

lemma flow_dual (x : σ → ι → Prop) [∀ p i, Decidable (x p i)]
    (k : ℝ) (hk : 0 < k) :
    (∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) < k ∧
      ∀ p, 1 ≤ ∑ i, if x p i then w i else 0) ∨
    ∃ (τ : Type) (_ : Fintype τ) (p : τ → σ) (m : τ → ℝ),
      (∀ j, 0 ≤ m j) ∧ (∑ j, m j) = k ∧
      ∀ i, (∑ j, if x (p j) i then m j else 0) ≤ 1 := by
  classical
  let e := fun p i => if x p i then k else 0
  have hf : (range e).Finite := by
    apply (finite_range (fun v : ι → Bool => fun i => if v i then k else 0)).subset
    rintro y ⟨p,rfl⟩
    exact ⟨fun i => decide (x p i), by simp [e]⟩
  by_cases hd : Disjoint (Iic (1 : ι → ℝ)) (convexHull ℝ (range e))
  · obtain ⟨w,hw,hlt,hc⟩ := flow_separate hf hd
    left
    refine ⟨fun i => k*w i,fun i => mul_nonneg hk.le (hw i),?_,?_⟩
    · rw [← Finset.mul_sum]
      simpa using mul_lt_mul_of_pos_left hlt hk
    · intro p
      simpa [e,ite_mul] using hc _ (mem_range_self p)
  right
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hd
  obtain ⟨τ,hτ,w,z,hw,hw',hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hy'
  choose p hp using hz
  refine ⟨τ,hτ,p,fun j => w j * k,fun j => mul_nonneg (hw j) hk.le,?_,?_⟩
  · rw [← Finset.sum_mul,hw',one_mul]
  · intro i
    have hle := (mem_Iic.mp hy) i
    have he : z = e ∘ p := funext fun j => (hp j).symm
    simpa [he,Finset.sum_apply,e,mul_ite] using hle

end TetrominoDeposition.Shells.Interior
