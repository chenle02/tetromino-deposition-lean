/-
Le Chen. Means along the past, and the letters kept by the smaller ring. For T:ring-sign, Step
5: Book, Chapter 13. The thinning of the smaller ring costs the factor L/(L+1) in a linear
lower bound.
-/
module

public import TetrominoDeposition.Ring.Sign.Coupling

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Ring.Sign

open Graphical

section Finite

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {E : Type} [MeasurableSpace E] [Finite E] [MeasurableSingletonClass E] {ν : Measure E}
  {W : Ω → ℕ → E}

lemma past_int [IsProbabilityMeasure ν] (h : IID P ν W) (F : List E → ℝ) (n : ℕ) :
    Integrable (fun ω => F (past (W ω) n)) P := by
  have hi : Integrable (fun v : Fin n → E => F (List.ofFn v)) (Measure.pi fun _ => ν) :=
    Integrable.of_finite
  simp_rw [past_ofFn]
  exact (h.prefix_law n).integrable_comp hi

lemma past_mean (h : IID P ν W) (F : List E → ℝ) (n : ℕ) :
    ∫ ω, F (past (W ω) n) ∂P = ∫ v, F (List.ofFn v) ∂(Measure.pi fun _ : Fin n => ν) := by
  simp_rw [past_ofFn]
  exact (h.prefix_law n).integral_comp
    (measurable_of_countable (fun v : Fin n → E => F (List.ofFn v))).aestronglyMeasurable

/-- Average the last entry first. -/
lemma past_step [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (h : IID P ν W)
    (F : List E → ℝ) (n : ℕ) :
    ∫ ω, F (past (W ω) (n+1)) ∂P = ∫ ω, (∫ a, F (past (W ω) n ++ [a]) ∂ν) ∂P := by
  let V := fun ω => fun j : Fin n => W ω j.val
  have hi : IndepFun V (fun ω => W ω n) P := by
    have := h.2.1.indepFun_finset (Finset.range n) {n} (by simp) (fun i => h.1.eval)
    exact this.comp
      (φ := fun v (j : Fin n) => v ⟨j.val, Finset.mem_range.mpr j.isLt⟩)
      (ψ := fun v => v ⟨n, Finset.mem_singleton_self n⟩)
      (measurable_of_countable _) (measurable_of_countable _)
  have hl : HasLaw (fun ω => (V ω, W ω n)) ((Measure.pi fun _ : Fin n => ν).prod ν) P :=
    hi.hasLaw_prod (h.prefix_law n) (h.2.2 n)
  let G : (Fin n → E) × E → ℝ := fun p => F (List.ofFn p.1 ++ [p.2])
  have e₁ := hl.integral_comp (f := G) (measurable_of_countable G).aestronglyMeasurable
  have e₂ := (h.prefix_law n).integral_comp (f := fun v => ∫ a, G (v, a) ∂ν)
    (measurable_of_countable _).aestronglyMeasurable
  rw [integral_prod _ Integrable.of_finite] at e₁
  simp_rw [past_succ, past_ofFn]
  exact e₁.trans e₂.symm

/-- A word and its reversal have one law. -/
lemma past_reverse (h : IID P ν W) (F : List E → ℝ) (n : ℕ) :
    ∫ ω, F (past (W ω) n).reverse ∂P = ∫ ω, F (past (W ω) n) ∂P := by
  have hr : HasLaw (fun ω (j : Fin n) => W ω (Fin.rev j).val) (Measure.pi fun _ : Fin n => ν) P :=
    (h.2.1.precomp (Fin.val_injective.comp Fin.rev_injective)).hasLaw_pi fun j =>
      h.2.2 (Fin.rev j).val
  have e := hr.integral_comp (f := fun v => F (List.ofFn v))
    (measurable_of_countable _).aestronglyMeasurable
  rw [past_mean h, ← e]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [comp_apply]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [past, Fin.rev]
  congr 1
  omega

end Finite

variable {L : ℕ} [NeZero L]

/-- The letters kept in a word of ticks. -/
def kept (l : List (Tick L)) : List (Letter L) :=
  (l.filter fun x => x.1 ≠ Fin.last L).map Prod.snd

omit [NeZero L] in
lemma kept_past (w : ℕ → Tick L) (n : ℕ) : kept (past w n) = keptPrefix w n := by
  simp [kept, past, keptPrefix, List.filter_map, comp_def]

omit [NeZero L] in
lemma kept_snoc (l : List (Tick L)) (x : Tick L) :
    kept (l ++ [x]) = if x.1 = Fin.last L then kept l else kept l ++ [x.2] := by
  by_cases h : x.1 = Fin.last L <;> simp [kept, List.filter_append, h]

/-- The mean over one tick. -/
lemma kept_step (μ : Measure Mark) [IsProbabilityMeasure μ] (F : List (Letter L) → ℝ)
    (l : List (Tick L)) :
    ∫ x, F (kept (l ++ [x])) ∂tickLaw L μ =
      ((L:ℝ)+1)⁻¹ * F (kept l) +
        (L:ℝ) * ((L:ℝ)+1)⁻¹ * ∫ a, F (kept l ++ [a]) ∂letterLaw L μ := by
  have hu (u : Fin (L+1)) : (uniformOn (univ : Set (Fin (L+1)))).real {u} = ((L:ℝ)+1)⁻¹ := by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast
    rfl
  rw [tickLaw, integral_prod _ Integrable.of_finite, integral_fintype Integrable.of_finite,
    Fin.sum_univ_castSucc]
  simp only [hu, kept_snoc, ite_true, Fin.castSucc_ne_last, ite_false, integral_const,
    probReal_univ, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Z : Ω → ℕ → Letter L} {W : Ω' → ℕ → Tick L}

/-- A linear lower bound in the number of letters survives the thinning. -/
theorem kept_linear (hz : IID P (letterLaw L μ) Z) (hw : IID Q (tickLaw L μ) W) (s : ℝ) (n : ℕ) :
    ∀ (F : List (Letter L) → ℝ) (c : ℝ), (∀ k : ℕ, c + s * k ≤ ∫ ω, F (past (Z ω) k) ∂P) →
      c + s * ((L:ℝ) * ((L:ℝ)+1)⁻¹) * n ≤ ∫ ω, F (keptPrefix (W ω) n) ∂Q := by
  have hL : (0:ℝ) < (L:ℝ)+1 := by positivity
  induction n with
  | zero =>
    intro F c h
    have := h 0
    simpa [past, keptPrefix] using this
  | succ n ih =>
    intro F c h
    let D : List (Letter L) → ℝ := fun l => ∫ a, F (l ++ [a]) ∂letterLaw L μ
    let F' : List (Letter L) → ℝ := fun l =>
      ((L:ℝ)+1)⁻¹ * F l + (L:ℝ) * ((L:ℝ)+1)⁻¹ * D l
    have e : ∫ ω, F (keptPrefix (W ω) (n+1)) ∂Q = ∫ ω, F' (keptPrefix (W ω) n) ∂Q := by
      simp_rw [← kept_past]
      rw [past_step hw (fun l => F (kept l))]
      simp_rw [kept_step]
      rfl
    have h' (k : ℕ) : (c + s * ((L:ℝ) * ((L:ℝ)+1)⁻¹)) + s * k ≤ ∫ ω, F' (past (Z ω) k) ∂P := by
      have i₁ := past_int hz F k
      have i₂ := past_int hz D k
      have e' : ∫ ω, F' (past (Z ω) k) ∂P = ((L:ℝ)+1)⁻¹ * ∫ ω, F (past (Z ω) k) ∂P +
          (L:ℝ) * ((L:ℝ)+1)⁻¹ * ∫ ω, F (past (Z ω) (k+1)) ∂P := by
        rw [past_step hz F k, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (i₁.const_mul _) (i₂.const_mul _)]
      rw [e']
      have a₁ := mul_le_mul_of_nonneg_left (h k) (inv_nonneg.mpr hL.le)
      have a₂ := mul_le_mul_of_nonneg_left (h (k+1))
        (mul_nonneg (Nat.cast_nonneg L) (inv_nonneg.mpr hL.le))
      have a₃ : ((L:ℝ)+1)⁻¹ + (L:ℝ) * ((L:ℝ)+1)⁻¹ = 1 := by field_simp; ring
      push_cast at a₂
      calc _ = (((L:ℝ)+1)⁻¹ + (L:ℝ) * ((L:ℝ)+1)⁻¹) * (c + s*k) + s * ((L:ℝ) * ((L:ℝ)+1)⁻¹) := by
            rw [a₃]; ring
        _ ≤ _ := by linarith
    rw [e]
    refine le_trans (le_of_eq ?_) (ih F' _ h')
    push_cast
    ring

end TetrominoDeposition.Ring.Sign
