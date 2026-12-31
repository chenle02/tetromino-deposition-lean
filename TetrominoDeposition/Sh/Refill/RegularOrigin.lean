/- Le Chen. R2. Regular radii. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.Condition

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ρ n e K ζ J : ℝ} {S : Scales} {d : Data}

lemma split_most {F G H : ℕ → Prop} {a b : ℝ} (ha : Most ρ n a F)
    (hb : Most ρ n b G) (he : a+b ≤ e)
    (ht : ∀ j ∈ scales ρ n, F j → G j → H j) : Most ρ n e H := by
  let I := scales ρ n
  have hs : (I.filter fun j => ¬ H j) ⊆
      (I.filter fun j => ¬ F j) ∪ (I.filter fun j => ¬ G j) := by
    intro j hj
    simp only [Finset.mem_union, Finset.mem_filter] at hj ⊢
    exact or_iff_not_imp_left.mpr fun hf =>
      ⟨hj.1, fun hg => hj.2 (ht j hj.1 (by by_contra h; exact hf ⟨hj.1,h⟩) hg)⟩
  have hc := Nat.cast_le (α := ℝ) |>.mpr
    ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at hc
  refine ⟨ha.1,hc.trans ((add_le_add ha.2 hb.2).trans ?_)⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right he (by positivity)

/-- The same exceptional pair event controls all witnesses and all actual
cuts at a given origin. No selection or measurability of a witness is used. -/
lemma regular_origin {z : ℤ × ℤ} {D₀ D C₁ C₂ C₃ δ ε v b₀ : ℝ}
    (he : 0 < e) (hD : (scales ρ d.n).Nonempty)
    {G : Set Ω} (hm : MeasurableSet G) (hp : P.real Gᶜ ≤ K)
    (hg : ∀ ω ∈ G, good (N ω))
    {fail : ℕ → Set (Ω × Ω)} (hf : ∀ j ∈ scales ρ d.n, MeasurableSet (fail j))
    (hb : (P.prod P).real {x | e/40 * ((scales ρ d.n).card : ℝ) <
      (((scales ρ d.n).filter fun j => x ∈ fail j).card : ℝ)} ≤ K)
    (ht : ∀ ω ∈ G, ∀ o ∈ bulk d.n d.T ρ, origin o = z → (trial d (N ω) o).Quiet →
      Most ρ d.n (e/2) fun j => ∀ p, Witness d (N ω) o (cap b₀ d.n) p →
        let Q := boxAt d S D o (radius j)
        Q.Original o (N ω) v D₀ C₁ δ ε p ∧ Q.Links (N ω) v C₂ p ∧
        ∀ y, (ω,y) ∉ fail j → Q.Fresh (N ω) (N y) ∧ (∃ m', Q.Filled (N ω) (N y) m') ∧
          ∀ m', Q.Filled (N ω) (N y) m' → Q.Pass m' v C₃ p) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real Eᶜ ≤ (1+40/e)*K ∧
      ∀ ω ∈ E, good (N ω) ∧ ∀ o ∈ bulk d.n d.T ρ, origin o = z →
        (trial d (N ω) o).Quiet →
        Most ρ d.n e fun j => ∀ p, Witness d (N ω) o (cap b₀ d.n) p →
          let Q := boxAt d S D o (radius j)
          Q.Original o (N ω) v D₀ C₁ δ ε p ∧ Q.Links (N ω) v C₂ p ∧
          Q.Works P N (N ω) v C₃ p := by
  obtain ⟨F,hF,hF',hgood⟩ := condition he hD hf (measureReal_nonneg.trans hp) hb
  refine ⟨G ∩ F,hm.inter hF,?_,fun ω hω => ⟨hg ω hω.1,?_⟩⟩
  · rw [compl_inter,add_mul,one_mul]
    exact (measureReal_union_le _ _).trans (add_le_add hp hF')
  intro o ho hz hq
  refine split_most (ht ω hω.1 o ho hz hq) (hgood ω hω.2) (by linarith) ?_
  intro j hj hold hnew p hw
  have h := hold p hw
  have hmeas : MeasurableSet {y | (ω,y) ∈ fail j} := measurable_prodMk_left (hf j hj)
  refine ⟨h.1,h.2.1,({y | (ω,y) ∈ fail j})ᶜ,hmeas.compl,?_,h.2.2⟩
  rw [probReal_compl_eq_one_sub hmeas]
  linarith

end TetrominoDeposition.Sh.Refill
