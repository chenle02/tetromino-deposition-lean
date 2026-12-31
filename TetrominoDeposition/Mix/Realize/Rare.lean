/-
Le Chen. The strips of one radius seldom fail a test at a much larger
one. The separation b comes before the fraction, since the constants of the shell tests do.
Book, Chapter 19. After `Exchange/Radii/Scarce`.
-/
module

public import TetrominoDeposition.Mix.Realize.Interface
public import TetrominoDeposition.Exchange.Radii.Scarce

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Realize

open Ages (Diagram)
open Exchange Exchange.Radii
open Shells.Variables (Band side span)
open Cell (AxisZ RecordZ Copies)

section OneDiagram

variable {S : Type*} [MeasurableSpace S]

/-- The bound for one shell, summed over the four strips. -/
theorem strips_rare {X : Diagram S} [IsProbabilityMeasure (copiesLaw X)]
    {U : Band → ℕ → RecordZ × RecordZ → ℝ} {F κ Z : ℝ} (hR : SeldomFails X U F κ Z)
    {l b : ℕ} {J : Set ℕ} (hJ : ∀ j ∈ J, l + b ≤ j) :
    (copiesLaw X).real (ageStrips X U κ Z l J)ᶜ ≤
      4 * (F * Real.exp (-(Z * Shells.Variables.radius b ^ κ))) := by
  let G (I : Band) : Set Copies := {z | ∃ j, Shells.Variables.radius b * span I ≤
    Shells.Variables.radius j ∧ z ∉ shellTest X U κ Z I j}
  have hs : (ageStrips X U κ Z l J)ᶜ ⊆
      (G (true,l) ∪ G (false,l)) ∪ (G (true,l+1) ∪ G (false,l+1)) := by
    intro z hz
    simp only [ageStrips, mem_compl_iff, mem_ofPred_eq, not_forall] at hz
    obtain ⟨j, hj, I, hI, hn⟩ := hz
    have hF : z ∈ G I := by
      refine ⟨j, ?_, hn⟩
      simp only [span, Shells.Variables.radius, ← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have := hJ j hj
      unfold Shells.Variables.level
      omega
    obtain ⟨e, k⟩ := I
    rcases hI with h | h <;> obtain rfl : k = _ := h <;> cases e
    · exact .inl (.inr hF)
    · exact .inl (.inl hF)
    · exact .inr (.inr hF)
    · exact .inr (.inl hF)
  have h (I : Band) := hR I b
  calc _ ≤ _ := measureReal_mono hs
    _ ≤ ((copiesLaw X).real (G (true,l)) + (copiesLaw X).real (G (false,l))) +
        ((copiesLaw X).real (G (true,l+1)) + (copiesLaw X).real (G (false,l+1))) :=
      (measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
    _ ≤ _ := by linarith [h (true,l), h (false,l), h (true,l+1), h (false,l+1)]

end OneDiagram

/-- The choice of the separation. -/
lemma separation {F κ Z : ℝ} (hκ : 0 < κ) (hZ : 1 ≤ Z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, 4 * (F * Real.exp (-(Z * Shells.Variables.radius b ^ κ))) ≤ ε := by
  have h1 : Tendsto (fun b : ℕ => Shells.Variables.radius b) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h2 : Tendsto (fun b : ℕ => Z * Shells.Variables.radius b ^ κ) atTop atTop :=
    ((tendsto_rpow_atTop hκ).comp h1).const_mul_atTop (by linarith)
  have h3 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul F).const_mul 4
  simp only [mul_zero] at h3
  exact h3.eventually_le_const hε

/-- The clause `Shells.rare` for the guard at one radius and every pair of cuts. The separation b
serves all fractions, all variables U and all cylinder factors. -/
theorem guard_rare {F κ Z : ℝ} (hκ : 0 < κ) (hZ : 1 ≤ Z) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ (X : Diagram Clock), Reads X.α X.law X.N X.B →
      ∀ (C : ℝ → ℤ → AxisZ → AxisZ), Translates C →
      Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2) →
      ∀ (A : ℝ → ℝ) (t₀ D : ℝ) (U : Band → ℕ → RecordZ × RecordZ → ℝ),
      ShellReaders X A t₀ D F U → SeldomFails X U F κ Z → ∀ (l : ℕ) (J : Set ℕ),
      (∀ j ∈ J, l + b ≤ j) → ∀ (H : ℝ) (o : Cut × Cut),
        (1 + ENNReal.ofReal K) * (X.law.prod X.law)
          (Prod.mk o ⁻¹' (view C H ⁻¹' ageStrips X U κ Z l J)ᶜ) ≤ ENNReal.ofReal ε := by
  have hk : 0 < 1 + max K 0 := by positivity
  filter_upwards [separation (F := F) hκ hZ (div_pos hε hk)] with b hb X Rd C hC hm A t₀ D U hU hR
    l J hJ H o
  have := X.prob
  have hc : MeasurePreserving (fun Y : Clock × Clock => view C H (o,Y)) (X.law.prod X.law)
    (copiesLaw X) := cut_reads Rd hC hm H o
  have hP : IsProbabilityMeasure (copiesLaw X) :=
    ⟨by rw [← hc.measure_preimage MeasurableSet.univ.nullMeasurableSet, preimage_univ,
      measure_univ]⟩
  have h1 : (X.law.prod X.law) (Prod.mk o ⁻¹' (view C H ⁻¹' ageStrips X U κ Z l J)ᶜ) =
      copiesLaw X (ageStrips X U κ Z l J)ᶜ :=
    hc.measure_preimage (strips_meas hU l J).compl.nullMeasurableSet
  have h2 : (1:ENNReal) + ENNReal.ofReal K = ENNReal.ofReal (1 + max K 0) := by
    rw [ENNReal.ofReal_add zero_le_one (le_max_right _ _), ENNReal.ofReal_one,
      ENNReal.ofReal_max]
    simp
  rw [h1, h2, ← ofReal_measureReal, ← ENNReal.ofReal_mul hk.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (1 + max K 0) * (ε / (1 + max K 0)) :=
        mul_le_mul_of_nonneg_left ((strips_rare hR hJ).trans hb) hk.le
    _ = ε := mul_div_cancel₀ _ hk.ne'

end TetrominoDeposition.Mix.Realize
