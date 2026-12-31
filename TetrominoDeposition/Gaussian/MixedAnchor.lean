/-
Le Chen. A mixed estimate with the additional competitor at the reference site. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Gaussian.OfferAnchor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

def jumpAt (n l : ℕ) (x : ℤ) (X : Profile ℝ) :=
  (X (x+l) - X x) / Real.sqrt n

def leftScores (n : ℕ) (f : ℤ → ℝ) (X : Profile ℝ) (i : ℤ) :=
  X i / Real.sqrt n + f i

variable {μ : Law} {n l : ℕ} {I : Finset ℤ}

def anchored (n : ℕ) (x : ℤ) (I : Finset ℤ) (hI : I.Nonempty)
    (f : ℤ → ℝ) (c : ℝ) (X : Profile ℝ) :=
  max (I.sup' hI (leftScores n f X)) (X x / Real.sqrt n + c) - X x / Real.sqrt n

def AnchorBound (μ : Law) (n l : ℕ) (x : ℤ) (I : Finset ℤ) (hI : I.Nonempty)
    (B : ℝ) : Prop :=
  ∀ (f : ℤ → ℝ) (c : ℝ),
    let w := fun X => jumpAt n l x X * anchored n x I hI f c X
    Integrable w μ ∧ |∫ X, w X ∂μ| ≤ B

lemma anchor_bound {δ : ℝ} (hp : ProfileInput μ) (hm : Mixed μ δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n l : ℕ), 1 ≤ n → 1 ≤ l → l ≤ n →
      ∀ (x : ℤ), 0 ≤ x → x ≤ n →
      ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ Finset.Icc (-4*(n:ℤ)) 0 →
      AnchorBound μ n l x I hI (C * ((5*(n:ℝ)) ^ (1-δ) / n)) := by
  obtain ⟨C,hC,h⟩ := hm
  refine ⟨C,hC,?_⟩
  intro n l hn hl hln x hx hxn I hI hs f c
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨g,hg⟩ := anchor_offer hI x (Real.sqrt_pos.mpr hnp) f c
  let J := insert (0 : ℤ) (I.image fun i => i-x)
  have hJ : J.Nonempty := Finset.insert_nonempty _ _
  have hsub : J ⊆ Finset.Icc (-((5*n:ℕ):ℤ)) 0 := by
    intro i hi
    rw [Finset.mem_Icc]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · omega
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have := Finset.mem_Icc.mp (hs hj)
    omega
  obtain ⟨hi,he⟩ := h (5*n) l hl (by omega) J hJ hsub g
  let T := fun (X : Profile ℝ) (i : ℤ) => X (x+i) - X x
  have ht : HasLaw T μ μ :=
    ⟨(Measurable.of_eval fun i => (measurable_pi_apply (x+i)).sub
      (measurable_pi_apply x)).aemeasurable,hp.2.2.1 x⟩
  let W := fun X : Profile ℝ => X l * offered J hJ g X
  have eq : (fun X => jumpAt n l x X * anchored n x I hI f c X) =
      fun X => W (T X) / n := by
    funext X
    have e : offered J hJ g (T X) / Real.sqrt n = anchored n x I hI f c X := hg X
    rw [← e,jumpAt,div_mul_div_comm,← sq,Real.sq_sqrt hnp.le]
  dsimp only
  rw [eq]
  refine ⟨(ht.integrable_comp hi).div_const _,?_⟩
  have ei : (∫ X, W (T X) ∂μ) = ∫ X, W X ∂μ := ht.integral_comp hi.aestronglyMeasurable
  rw [integral_div,ei,abs_div,abs_of_pos hnp,
    ← mul_div_assoc]
  push_cast at he
  exact div_le_div_of_nonneg_right he hnp.le

end TetrominoDeposition.Gaussian
