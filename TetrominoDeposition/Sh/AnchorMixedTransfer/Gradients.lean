/-
Le Chen. The gradient estimate on every bond of one common run. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorMixedTransfer.Common
public import TetrominoDeposition.Graphical.Space
public import TetrominoDeposition.Gaussian.MixedTransferClosure.Rates

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Sh.Transfer

open Graphical Speed Ages Gaussian.Transfer

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

lemma translated_clocks (h : Clocks P N) (i : ℤ) : Clocks P (shift i ∘ N) := by
  have hm : Measurable (shift i : Counts → Counts) :=
    Measurable.of_eval fun x => measurable_pi_apply (x+i)
  exact ⟨hm.comp h.1, h.2.1.mono fun ω hω x => hω (x+i),
    h.2.2.1.precomp (g := fun x => x+i) (fun _ _ => add_right_cancel),
    fun x => h.2.2.2.1 (x+i), fun x => h.2.2.2.2 (x+i)⟩

lemma translated_run {n : Counts} (hn : good n) (i : ℤ) (t : Time) (X : Profile ℝ) :
    run 1 (shift i n) full 0 (shift i X) t = shift i (run 1 n full 0 X t) :=
  translate_flow (reads_step 1) hn (Cell.marks full) i 0 X t

lemma flat_score {n : Counts} (hn : good n) (t : Time) (i : ℤ) :
    score 1 n full i (Cell.initialWindow t) .output 0 = xi 1 n t 0 i := by
  rw [← incoming hn, zero_mul, sub_zero]
  rfl

lemma translated_flat {n : Counts} (hn : good n) (i : ℤ) (t : Time) (x : ℤ) :
    xi 1 (shift i n) t 0 x = xi 1 n t 0 (x+i) := by
  simp only [xi, zero_mul]
  exact congrFun (translated_run hn i t (fun _ => 0)) x

/-- Repinning before evolution contributes the same constant at each output.
Use the attaining word on each side of the comparison. -/
lemma run_repin {n : Counts} (hn : good n) (X : Profile ℝ) (t : Time) (y : ℤ) :
    run 1 n full 0 (repin X) t y = run 1 n full 0 X t y - X 0 := by
  have a := run_max (ρ := 1) (b := full) (s := 0) (t := t) (y := y) hn (repin X)
  have b := run_max (ρ := 1) (b := full) (s := 0) (t := t) (y := y) hn X
  obtain ⟨x, v, cs, h, e⟩ := a.1
  obtain ⟨x', v', cs', h', e'⟩ := b.1
  have ha := a.2 ⟨x', v', cs', h', rfl⟩
  have hb := b.2 ⟨x, v, cs, h, rfl⟩
  simp only [repin] at e ha ⊢
  linarith only [ha, hb, e, e']

lemma translated_grad {n : Counts} (hn : good n) (i : ℤ) (hi : good (shift i n))
    (X : Profile ℝ) (t : Time) :
    grad (run 1 (shift i n) full 0 (repin (shift i X)) t) 0 =
      grad (run 1 n full 0 X t) i := by
  unfold grad
  rw [run_repin hi, run_repin hi, translated_run hn, sub_sub_sub_cancel_right]
  simp [shift, add_comm]

variable [IsProbabilityMeasure P] {σ : Gaussian.Law} {b : ℝ → ℝ} {C t₀ : ℝ}

/-- Apply Q10 to shifted clocks. The first coordinate is shifted and
repinned before reading it. This preserves the product law. -/
lemma all_bonds (hN : Clocks P N) (hs : AnchorAttains.{u} 0 σ)
    (h : ∀ N' : Ω → Counts, Clocks P N' → AnchorGradientBound P N' σ b C t₀)
    (t : Time) (ht : t₀ ≤ t.val) (i : ℤ) :
    let E := fun z : Profile ℝ × Ω =>
      jump (repin (run 1 (N z.2) full 0 z.1 t)) (flatField N t z.2) i
    Integrable E (σ.prod P) ∧ (∫ z, E z ∂σ.prod P) ≤ C / b t := by
  let _ := hs.1
  have hi := translated_clocks hN i
  let τ := fun X : Profile ℝ => repin (shift i X)
  have mp : MeasurePreserving τ σ σ := by
    refine ⟨Measurable.of_eval fun x => ?_, (hs.2.2.1 i).map_eq⟩
    exact (measurable_pi_apply (x+i)).sub (measurable_pi_apply (0+i))
  have law := (mp.prod (MeasurePreserving.id P)).hasLaw
  let D := fun z : Profile ℝ × Ω =>
    |grad (run 1 ((shift i ∘ N) z.2) full 0 z.1 t) 0 - anchorBond (shift i ∘ N) t 0 0 z.2|
  obtain ⟨hint, he⟩ := h _ hi t ht
  intro E
  have e : E =ᵐ[σ.prod P] D ∘ Prod.map τ id := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      ((depth_and_good hN).2.and (depth_and_good hi).2)] with z hz
    change good (N z.2) ∧ good (shift i (N z.2)) at hz
    simp only [E, D, Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, τ]
    rw [translated_grad hz.1 i hz.2]
    simp only [anchorBond, jump, flatField, grad, repin, sub_sub_sub_cancel_right,
      Function.comp_apply, translated_flat hz.1, zero_add]
    rw [add_comm (1 : ℤ) i]
  exact ⟨(law.integrable_comp hint).congr e.symm, (integral_congr_ae e).trans_le
    ((law.integral_comp hint.aestronglyMeasurable).trans_le he)⟩

end TetrominoDeposition.Sh.Transfer
