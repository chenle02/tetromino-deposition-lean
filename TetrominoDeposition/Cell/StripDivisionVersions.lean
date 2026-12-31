/-
Le Chen. Choose one flag per parent and one reading per child. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripDivisionSingle
public import TetrominoDeposition.Cell.StripFlagClosure
public import TetrominoDeposition.Cell.StripClipClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripDivision

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
  {s l : Time} {n W : ℕ} {B C π : ℝ}

lemma flags_for (hc : MarkedClocks α ρ frames flags) (T t : Time)
    (u : ℝ) (b : Bool) (m z q : ℝ) (hs : (n:Time)*l = s) (p : Fin n → SlideList) :
    let I := parentTest ρ tape (recordScore T u) b m z q t s ∘ tape
    (∫ f, I f ∂ρ) ≤ C*π →
    ∃ w : Film → ℝ, Measurable w ∧ (∀ f, w f = 0 ∨ w f = 1) ∧ w =ᵐ[ρ] I ∧
      ρ.real {f | w f = 1} ≤ C*π ∧
      ∀ (k : Fin n) f g, w (refreshChild (t+(k.val:Time)*l) l (p k) f g) = w f := by
  intro I hi
  obtain ⟨w,hw,hb,he,_,hx⟩ :=
    stripFlag α ρ hc t s (recordScore T u) b m z q (film_score_ae hc T u)
  refine ⟨w,hw,hb,he,?_,fun k => hx _ _ ((StripVisits.endpoint k l).trans_eq hs) (p k)⟩
  have h : {f | w f = 1}.indicator (fun _ => (1:ℝ)) = w := by
    funext f
    rcases hb f with h|h <;> simp [Set.indicator,h]
  have hm : MeasurableSet {f | w f = 1} := hw (measurableSet_singleton _)
  rw [← integral_congr_ae he] at hi
  have heq := integral_indicator (μ := ρ) (f := fun _ => (1:ℝ)) hm
  rw [h,setIntegral_const,smul_eq_mul,mul_one] at heq
  exact heq.ge.trans hi

lemma version (hc : MarkedClocks α ρ frames flags) (t : Time) (hs : (n:Time)*l = s)
    (k : Fin n) (p : SlideList) (hp : endsBy p l) (hW : 0 < W) (L : ℕ)
    (Φ : Catalogue → ℝ) (hb : 0 ≤ B) (hΦ : MemLp (Φ ∘ tape) 2 ρ) :
    let Y := clippedChild ρ tape Φ t s ((k.val:Time)*l) l B
    let a := t+(k.val:Time)*l
    (∫ f, (Y ∘ tape) f ^ 2 ∂ρ) ≤ C*π*B^2 →
    ∃ Z : Counts × Bits → ℝ, Measurable Z ∧
      (∀ᵐ f ∂ρ, Z (frames f,flags f) = Y (tape f) ∧ |Z (frames f,flags f)| ≤ 2*B) ∧
      Centered ρ a l p W L Z (averageSlide Y a l W L ∘ tape) ∧
      (∫ f, Z (frames f,flags f) ^ 2 ∂ρ) ≤ C*π*B^2 := by
  intro Y a h
  obtain ⟨Z,hz,he,hu⟩ :=
    stripClip α ρ hc t s _ l ((StripVisits.endpoint k l).trans_eq hs) B Φ hb hΦ
  obtain ⟨h₁,h₂,_⟩ := hu p W L hp hW
  refine ⟨Z,hz,he,⟨h₁.mono fun _ hf => hf.2,h₂⟩,le_trans (le_of_eq (integral_congr_ae ?_)) h⟩
  filter_upwards [he] with f hf
  exact congrArg (fun x : ℝ => x^2) hf.1

end StripDivision

end TetrominoDeposition.Cell
