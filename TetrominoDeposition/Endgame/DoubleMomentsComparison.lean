/-
Le Chen. Comparison on the grid for two possibly atomic laws. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.DoubleMomentsProduct

@[expose] public section
noncomputable section

open MeasureTheory Filter Finset

namespace TetrominoDeposition.Endgame.Three

variable {P Q : Measure Point} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma offer_int (hp : ∀ i, Integrable (fun x : Point => x i) P) (z : Point) :
    Integrable (offer z) P :=
  (integrable_const (0 : ℝ)).sup (((hp 0).sub (integrable_const (z 0))).sup
    (((hp 1).sub (integrable_const (z 1))).sup ((hp 2).sub (integrable_const (z 2)))))

namespace Mesh

variable (g : Mesh)

lemma approx_int (hp : ∀ i, Integrable (fun x : Point => x i) P)
    (s : List (Fin 3)) (z : Point) : Integrable (g.approxProduct s z) P := by
  induction s generalizing z with
  | nil =>
    exact ((integrable_const g.h).add (offer_int hp (shift g.h z))).sub (offer_int hp z)
  | cons i s ih =>
    exact ((ih z).const_mul g.L).sub
      ((integrable_finsetSum (range g.n) fun j _ => ih (capAt i (g.grid j) z)).const_mul g.h)

lemma integral_step (hp : ∀ i, Integrable (fun x : Point => x i) P)
    (i : Fin 3) (s : List (Fin 3)) (z : Point) :
    (∫ x, g.approxProduct (i :: s) z x ∂P) =
      g.step i (fun w => ∫ x, g.approxProduct s w x ∂P) z := by
  have hi (j : ℕ) (_ : j ∈ range g.n) := g.approx_int hp s (capAt i (g.grid j) z)
  simp only [approxProduct, step]
  rw [integral_sub ((g.approx_int hp s z).const_mul g.L)
       ((integrable_finsetSum _ hi).const_mul g.h),
    integral_const_mul, integral_const_mul, integral_finsetSum _ hi]

lemma integral_ramp (hp : ∀ i, Integrable (fun x : Point => x i) P) (z : Point) :
    (∫ x, ramp g.h z x ∂P) = g.h + (∫ x, offer (shift g.h z) x ∂P) - ∫ x, offer z x ∂P := by
  have hi := offer_int hp (shift g.h z)
  have hj : Integrable (fun x => g.h + offer (shift g.h z) x) P := (integrable_const g.h).add hi
  simp only [ramp]
  rw [integral_sub hj (offer_int hp z),
    integral_add (integrable_const g.h) hi, integral_const, probReal_univ, one_smul]

lemma potential (hp : ∀ i, Integrable (fun x : Point => x i) P)
    (hq : ∀ i, Integrable (fun x : Point => x i) Q) {D : ℝ} (hd : 0 ≤ D)
    (ho : ∀ z, |(∫ x, offer z x ∂P) - (∫ x, offer z x ∂Q)| ≤ D)
    (s : List (Fin 3)) :
    ∃ U : Point → ℝ, (∀ z, |U z| ≤ (5*g.L)^s.length * D) ∧
      ∀ z, |g.L * (((∫ x, g.approxProduct s z x ∂P) -
        (∫ x, g.approxProduct s z x ∂Q)) - (U (shift g.h z) - U z))| ≤
        g.h * ((5*g.L)^s.length * D) := by
  induction s with
  | nil =>
    refine ⟨fun z => (∫ x, offer z x ∂P) - (∫ x, offer z x ∂Q), by simpa using ho, ?_⟩
    intro z
    rw [approxProduct, g.integral_ramp hp, g.integral_ramp hq]
    ring_nf
    simpa using mul_nonneg g.pos.le hd
  | cons i s ih =>
    obtain ⟨U, hu, hf⟩ := ih
    rw [List.length_cons, pow_succ', mul_assoc]
    refine ⟨g.step i U, ?_, ?_⟩
    · intro z
      have hl := g.positive
      exact (g.step_bound i hu z).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · intro z
      have hs := g.step_difference i hu hf z
      rw [g.integral_step hp, g.integral_step hq]
      have he := g.step_linear i (fun w => ∫ x, g.approxProduct s w x ∂P)
        (fun w => ∫ x, g.approxProduct s w x ∂Q) 1 z
      simp only [one_mul] at he
      rw [← he]
      exact hs

/-- Remove the orthant test by summing along one diagonal above the cube. -/
lemma compare (hp : ∀ i, Integrable (fun x : Point => x i) P)
    (hq : ∀ i, Integrable (fun x : Point => x i) Q) {D : ℝ} (hd : 0 ≤ D)
    (ho : ∀ z, |(∫ x, offer z x ∂P) - (∫ x, offer z x ∂Q)| ≤ D)
    (s : List (Fin 3)) {A B : ℝ}
    (ep : ∀ z : Point, (∀ i, g.L ≤ z i) →
      |g.L * ((∫ x, g.approxProduct s z x ∂P) - g.h * ∫ x, poly s x ∂P)| ≤ g.h * A)
    (eq : ∀ z : Point, (∀ i, g.L ≤ z i) →
      |g.L * ((∫ x, g.approxProduct s z x ∂Q) - g.h * ∫ x, poly s x ∂Q)| ≤ g.h * B) :
    |g.L * ((∫ x, poly s x ∂P) - (∫ x, poly s x ∂Q))| ≤
      A + B + (5*g.L)^s.length * D + (5*g.L)^s.length * D := by
  obtain ⟨U,hu,hf⟩ := g.potential hp hq hd ho s
  apply g.telescope hu
  intro z hz
  have ha := ep z hz
  have hb := eq z hz
  specialize hf z
  rw [abs_le] at ha hb hf ⊢
  constructor <;> linarith

end Mesh

end TetrominoDeposition.Endgame.Three
