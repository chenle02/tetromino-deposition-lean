/- Le Chen. From the finite pair laws at one step to reversibility
and the law of the output pinned at zero. -/
module

public import TetrominoDeposition.Goe.GeoBrownian.Interfaces
import Mathlib.Probability.Process.FiniteDimensionalLaws

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Goe.Geo

/-- View two paths as one process with values in ℝ × ℝ. For any finite set
of sites, first include the origin and then forget the extra coordinate. -/
private lemma pair_of_finsets {A : Type} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {F G : A → (ℝ → ℝ) × (ℝ → ℝ)} (mF : Measurable F) (mG : Measurable G)
    (law : ∀ J : Finset ℝ, 0 ∈ J → IdentDistrib
      (fun q => (J.restrict (F q).1, J.restrict (F q).2))
      (fun q => (J.restrict (G q).1, J.restrict (G q).2)) μ μ) :
    IdentDistrib F G μ μ := by
  classical
  let zip := fun (p : (ℝ → ℝ) × (ℝ → ℝ)) (x : ℝ) => (p.1 x, p.2 x)
  let split := fun p : ℝ → ℝ × ℝ => ((fun x => (p x).1), fun y => (p y).2)
  have mz : Measurable zip := by unfold zip; fun_prop
  have ms : Measurable split := by unfold split; fun_prop
  suffices h : IdentDistrib (zip ∘ F) (zip ∘ G) μ μ from h.comp ms
  refine (identDistrib_iff_forall_finset_identDistrib
    (X := fun x q => zip (F q) x) (Y := fun x q => zip (G q) x)
    (mz.comp mF).aemeasurable (mz.comp mG).aemeasurable).mpr ?_
  intro I
  let J := insert (0 : ℝ) I
  let e : I → J := fun i => ⟨i.val, Finset.mem_insert_of_mem i.property⟩
  let pick := fun (p : (J → ℝ) × (J → ℝ)) (i : I) => (p.1 (e i), p.2 (e i))
  have mp : Measurable pick := by unfold pick; fun_prop
  exact (law J (Finset.mem_insert_self _ _)).comp mp

/-- At a fixed kernel, the finite pair laws give the full pair law.
Pinning its second path cancels the common shift and recovers the input law. -/
lemma lift_pair {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
    {K : Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ} (hb : LineBrownian Q 2 B)
    (mY : Measurable (fun q : Ω × S => fullOutput (K q.1) (B q.2)))
    (mX : Measurable (fun q : Ω × S => reverseInput (K q.1) (B q.2)))
    (law : ∀ J : Finset ℝ, 0 ∈ J → IdentDistrib
      (fun q : Ω × S => (J.restrict (B q.2), J.restrict (fullOutput (K q.1) (B q.2))))
      (fun q : Ω × S =>
        (J.restrict (fun x => reverseInput (K q.1) (B q.2) x - reverseInput (K q.1) (B q.2) 0),
         J.restrict (fun y => B q.2 y - reverseInput (K q.1) (B q.2) 0))) (P.prod Q) (P.prod Q)) :
    IdentDistrib (fun q : Ω × S => (B q.2, fullOutput (K q.1) (B q.2)))
      (fun q : Ω × S =>
        (fun x => reverseInput (K q.1) (B q.2) x - reverseInput (K q.1) (B q.2) 0,
         fun y => B q.2 y - reverseInput (K q.1) (B q.2) 0)) (P.prod Q) (P.prod Q) ∧
    IdentDistrib (fun (q : Ω × S) y => forward (K q.1) (B q.2) y - forward (K q.1) (B q.2) 0)
      B (P.prod Q) Q := by
  have mb : Measurable (fun q : Ω × S => B q.2) := hb.measurable.comp measurable_snd
  have mr : Measurable (fun q : Ω × S =>
      (fun x => reverseInput (K q.1) (B q.2) x - reverseInput (K q.1) (B q.2) 0,
       fun y => B q.2 y - reverseInput (K q.1) (B q.2) 0)) := by
    refine Measurable.prodMk (.of_eval fun x => ?_) (.of_eval fun y => ?_)
    · exact (mX.eval (a := x)).sub (mX.eval (a := 0))
    · exact (mb.eval (a := y)).sub (mX.eval (a := 0))
  have pair := pair_of_finsets (μ := P.prod Q) (mb.prodMk mY) mr law
  refine ⟨pair, ?_⟩
  have pin : Measurable (fun (p : (ℝ → ℝ) × (ℝ → ℝ)) (y : ℝ) => p.2 y - p.2 0) := by
    fun_prop
  have centered := pair.comp pin
  simp only [Function.comp_def, sub_sub_sub_cancel_right, hb.pinned, sub_zero] at centered
  exact centered.trans
    (((measurePreserving_snd (μ := P) (ν := Q)).hasLaw.identDistrib HasLaw.id).comp hb.measurable)

end TetrominoDeposition.Goe.Geo
