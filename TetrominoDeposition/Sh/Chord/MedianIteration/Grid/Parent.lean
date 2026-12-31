/-
Le Chen. P:sh-chord A4c. Average the marked lists under the original parent flag. Book,
Chapters 14 and 20. Adapted from Cell/StripMarkedMoments and StripMarkedParent.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Grid.Lists
public import TetrominoDeposition.Sh.Chord.MedianIteration.Siblings.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Sh.Link.Marked.Grid

open Graphical Cell
open Cell.Chord (SlideList endsBy clippedChild shifts stripMark markLength)

variable {ρ : Measure Film} [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure ρ] in
lemma scale_mean {F : Set Film} {A C π z : ℝ} {n : ℕ}
    (hf : ρ.real F ≤ C*π) (ha : 1 ≤ A)
    (h : z ≤ ρ.real F * (2*n*A^(-(65:ℝ)))) :
    z ≤ 2*C*π*n*A^(-(65:ℝ)) := by
  exact (h.trans (mul_le_mul_of_nonneg_right hf (by positivity))).trans (le_of_eq (by ring))

omit [IsProbabilityMeasure ρ] in
lemma scale_fourth {F : Set Film} {B C π z : ℝ}
    (hf : ρ.real F ≤ C*π) (h : z ≤ 96 * ρ.real F * B^4) :
    z ≤ 96*C*π*B^4 := by
  rw [mul_assoc (96:ℝ) C π]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (by norm_num)) (by positivity))

lemma parent {μ : Measure Mark} [IsProbabilityMeasure μ] {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hc : Inputs μ ρ frames flags) (t : Time)
    {s l : Time} {n W L K : ℕ} {A S C π : ℝ} {Φ : Catalogue → ℝ}
    (hb : budget n L K A S) (ha : 1 ≤ A) (hs : 0 < S)
    (hl : (n:Time)*l = s) (hW : 0 < W) (hΦ : MemLp (Φ ∘ tape) 2 ρ)
    (p : Fin n → SlideList) (w : Film → ℝ) (Z : Fin n → Catalogue → ℝ)
    (hp : ∀ k, endsBy (p k) l)
    (hw : Measurable w ∧ ρ.real {f | w f = 1} ≤ C*π ∧
      ∀ k f g, w (refreshChild (t+(k.val:Time)*l) l (p k) f g) = w f)
    (hz : ∀ k, Measurable (Z k) ∧ (∀ᵐ f ∂ρ,
      Z k (tape f) = clippedChild ρ tape Φ t s ((k.val:Time)*l) l (A^2*S) (tape f) ∧
      |Z k (tape f)| ≤ 2*(A^2*S))) :
    let D := fun k => filmDiff ρ (t+(k.val:Time)*l) l (p k) W L (Z k)
    let F := {f | w f = 1}
    let M := stripMark D A S
    let Y := F.indicator fun f => (markLength M K ⌊2*(n:ℝ)*A^100⌋₊ f:ℝ)
    let e := fun k f => ∑ x ∈ shifts K, D k x f ^ 2
    (Integrable Y ρ ∧ (∫ f, Y f ∂ρ) ≤ 2*C*π*n*A^(-(65:ℝ))) ∧
    NullMeasurableSet F ρ ∧ ∀ k,
      (∀ x, NullMeasurableSet (M k x) ρ ∧ Integrable (D k x) ρ) ∧
      IntegrableOn (fun f => e k f ^ 2) F ρ ∧
      (∫ f in F, e k f ^ 2 ∂ρ) ≤ 96*C*π*(A^2*S)^4 := by
  intro D F M Y e
  have hB : 0 ≤ A^2*S := by positivity
  obtain ⟨hx,hd,he,hi,hy,hu⟩ :=
    markStripSiblings μ ρ hc t s l n W L _ Φ hl hW hB hΦ p Z hp hz
  obtain ⟨hf,hh⟩ := hu w hw.1 hw.2.2
  have h := section_bound hb he hi (hy.mono fun _ h => h.1)
  obtain ⟨hint,hmean⟩ := average hx hw.1 hf (length_int hd _ _) h
  refine ⟨⟨hint,scale_mean hw.2.1 ha hmean⟩,
    (measurableSet_eq_fun hw.1 measurable_const).nullMeasurableSet,?_⟩
  intro k
  obtain ⟨hj,hj'⟩ := hh k (shifts K)
  refine ⟨fun x => ⟨(mark_meas hd k x).nullMeasurableSet,?_⟩, hj,scale_fourth hw.2.1 hj'⟩
  exact Siblings.difference_int hc _ (hp k) hW hB (hz k).1 ((hz k).2.mono fun _ hf => hf.2) L x

end TetrominoDeposition.Sh.Link.Marked.Grid
