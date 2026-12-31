/-
Le Chen. Countable tests for a displacement penalty and a weak endpoint order. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.SlabLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

namespace Signs

def passes (W d r : ℝ) (f : ℝ → ℝ) (pos : Bool) (H : ℤ → ℤ → ℤ → Prop) :=
  ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧ (if pos then y ≤ x else x ≤ y) ∧
    ∃ k : ℤ, H x y k ∧ f (|(x:ℝ)-y|) < d*k-r

lemma passes_meas {S : Type*} [MeasurableSpace S] {H : S → ℤ → ℤ → ℤ → Prop}
    (h : ∀ x y k, MeasurableSet {g | H g x y k}) (W d r : ℝ) (f : ℝ → ℝ) (pos : Bool) :
    MeasurableSet {g | passes W d r f pos (H g)} := by
  simp only [passes,ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter (MeasurableSet.iUnion fun k =>
        (h x y k).inter (MeasurableSet.const _))))

lemma passes_neg {W d r : ℝ} {f : ℝ → ℝ} {pos : Bool} {H H' : ℤ → ℤ → ℤ → Prop}
    (he : ∀ x y k, H' x y k ↔ H (-x) (-y) k)
    (hp : passes W d r f pos H) : passes W d r f (!pos) H' := by
  obtain ⟨x,y,hx,hy,hs,k,hk,hq⟩ := hp
  refine ⟨-x,-y,by simpa using hx,by simpa using hy,?_,k,?_,?_⟩
  · cases pos <;> simpa using hs
  · simpa only [he,neg_neg] using hk
  · rw [Int.cast_neg,Int.cast_neg,neg_sub_neg,abs_sub_comm]
    exact hq

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {a t : ℝ}

def signed (X : Diagram Ω) (a t W : ℝ) (f : ℝ → ℝ) (pos : Bool) : Set Ω :=
  {ω | ∃ x y : ℤ, |(x:ℝ)| ≤ W ∧ |(y:ℝ)| ≤ W ∧ (if pos then y ≤ x else x ≤ y) ∧
    ∃ q, X.HasScore a t 0 x y ω q ∧ f (|(x:ℝ)-y|) < q}

lemma signed_iff {ω : Ω} {H : ℤ → ℤ → ℤ → Prop}
    (he : ∀ x y k, H x y k ↔ X.slabWeight a t x y ω = ↑k)
    (W : ℝ) (f : ℝ → ℝ) (pos : Bool) :
    ω ∈ signed X a t W f pos ↔ passes W X.d (X.drift*t) f pos H := by
  simp only [signed,mem_ofPred_eq,HasScore,zero_mul,add_zero,passes,he,slabWeight]
  constructor
  · rintro ⟨x,y,hx,hy,hs,_,⟨k,hk,rfl⟩,hq⟩
    exact ⟨x,y,hx,hy,hs,k,hk,hq⟩
  · rintro ⟨x,y,hx,hy,hs,k,hk,hq⟩
    exact ⟨x,y,hx,hy,hs,_,⟨k,hk,rfl⟩,hq⟩

lemma signed_test (hk : X.KernelInput) (ht : 0 ≤ t) (W : ℝ) (f : ℝ → ℝ) (pos : Bool) :
    ∃ U : Set ClockField, MeasurableSet U ∧ ∀ a : ℝ, 0 ≤ a →
      signed X a t W f pos =ᵐ[X.law] X.shiftedRecord a t 0 ⁻¹' U := by
  obtain ⟨R,hm,hr⟩ := hk.2.2.1 t ht
  refine ⟨_,passes_meas hm W X.d (X.drift*t) f pos,fun a ha => ?_⟩
  filter_upwards [hr a ha 0] with ω hω
  have he (x y k : ℤ) : R (X.shiftedRecord a t 0 ω) x y k ↔
      X.slabWeight a t x y ω = ↑k := by
    have h' : R (X.shiftedRecord a t 0 ω) x y k ↔
        X.slabWeight a t (x+0) (y+0) ω = ↑k := hω x y k
    simpa only [add_zero] using h'
  exact signed_iff he W f pos

end Signs

end TetrominoDeposition.Ages.Diagram
