/-
Le Chen. L:goe-adjoint, part 1, for the reference field of T:goe-flat. Proofs for many layers
of the exponential model (part C2): the reverse array, the mean of the output at zero, and the
exact symmetry of the pinned pair at one half. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.ExpArrayTarget
public import TetrominoDeposition.Goe.ExpRowsProof

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Measure

namespace TetrominoDeposition.Goe.ExpLayer

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ρ : ℝ} {W : Ω → ℤ → ℝ}
  {η : Ω → ℕ → ℤ → ℝ}

/-! ### The reverse array -/

/-- After l layers: the increments of the last row, the reverse weights of the first l layers and
the weights of the other layers. -/
def state (W : ℤ → ℝ) (η : ℕ → ℤ → ℝ) (l : ℕ) : ℤ ⊕ ℕ × ℤ → ℝ :=
  Sum.elim (diff (rows W η l)) fun p => if p.1 < l then backs W η p.1 p.2 else η p.1 p.2

/-- The laws of the entries of the state. -/
def stateLaw (ρ : ℝ) : ℤ ⊕ ℕ × ℤ → Measure ℝ := Sum.elim (fun _ => stepLaw ρ) fun _ => expMeasure 1

lemma stateLaw_probability (h0 : 0 < ρ) (h1 : ρ < 1) (s : ℤ ⊕ ℕ × ℤ) :
    IsProbabilityMeasure (stateLaw ρ s) := by
  have := exp_probability one_pos
  have := stepLaw_probability h0 h1
  unfold stateLaw
  infer_instance

lemma state_start [IsProbabilityMeasure P] (h0 : 0 < ρ) (h1 : ρ < 1)
    (h : StationaryStart P ρ W η) :
    HasLaw (fun ω => state (W ω) (η ω) 0) (infinitePi (stateLaw ρ)) P := by
  have := stateLaw_probability h0 h1
  have e : (fun ω => state (W ω) (η ω) 0) =
      fun ω s => Sum.elim (diff (W ω)) (fun p : ℕ × ℤ => η ω p.1 p.2) s := by
    funext ω s
    rcases s with i | p <;> simp [state, rows]
  rw [e]
  refine (joint_iff (X := fun s ω => Sum.elim (diff (W ω)) (fun p : ℕ × ℤ => η ω p.1 p.2) s)).2
    ⟨?_, h.independent⟩
  rintro (i | p)
  exacts [h.step i, h.weight p.1 p.2]

/-- The state seen from the layer l: its row, its weights, and the other variables. -/
lemma state_open (h0 : 0 < ρ) (h1 : ρ < 1) {l : ℕ}
    (h : HasLaw (fun ω => state (W ω) (η ω) l) (infinitePi (stateLaw ρ)) P) :
    Joint P (stepLaw ρ) (expMeasure 1) (fun _ : {k : ℕ // k ≠ l} × ℤ => expMeasure 1)
      (fun ω => diff (rows (W ω) (η ω) l)) (fun ω => η ω l)
      fun ω r => state (W ω) (η ω) l (.inr (r.1, r.2)) := by
  have := stateLaw_probability h0 h1
  let f : (ℤ ⊕ ℤ) ⊕ {k : ℕ // k ≠ l} × ℤ → ℤ ⊕ ℕ × ℤ :=
    Sum.elim (Sum.elim .inl fun i => .inr (l, i)) fun r => .inr (r.1, r.2)
  have inj : Function.Injective f := by
    rintro ((i | i) | ⟨⟨k, hk⟩, i⟩) ((j | j) | ⟨⟨m, hm⟩, j⟩) h <;>
      simp_all [f, eq_comm] <;> omega
  have := law_precomp h inj
  unfold Joint
  convert this using 1
  · funext ω s; rcases s with (i | i) | r <;> simp [f, state]
  · congr 1; funext s; rcases s with (i | i) | r <;> rfl

lemma state_next (h0 : 0 < ρ) (h1 : ρ < 1) {l : ℕ}
    (h : HasLaw (fun ω => state (W ω) (η ω) l) (infinitePi (stateLaw ρ)) P) :
    HasLaw (fun ω => state (W ω) (η ω) (l + 1)) (infinitePi (stateLaw ρ)) P := by
  classical
  have := exp_probability one_pos
  have := stepLaw_probability h0 h1
  have next := layer h0 h1 (state_open h0 h1 h)
  let g : ℤ ⊕ ℕ × ℤ → (ℤ ⊕ ℤ) ⊕ {k : ℕ // k ≠ l} × ℤ :=
    Sum.elim (fun i => .inl (.inl i)) fun p =>
      if q : p.1 = l then .inl (.inr p.2) else .inr (⟨p.1, q⟩, p.2)
  have inj : Function.Injective g := by
    rintro (i | ⟨k, i⟩) (j | ⟨m, j⟩) h
    · simpa [g] using h
    · by_cases hm : m = l <;> simp [g, hm] at h
    · by_cases hk : k = l <;> simp [g, hk] at h
    · by_cases hk : k = l <;> by_cases hm : m = l <;> simp_all [g]
  have := law_precomp next inj
  convert this using 1
  · funext ω s
    rcases s with i | ⟨k, i⟩
    · rfl
    · by_cases hk : k = l
      · subst hk
        simp [g, state, backs]
      · have : k ≤ l ↔ k < l := by omega
        simp [g, state, hk, this]
  · congr 1
    funext s
    rcases s with i | ⟨k, i⟩
    · rfl
    · by_cases hk : k = l <;> simp [g, stateLaw, hk]

lemma state_law [IsProbabilityMeasure P] (h0 : 0 < ρ) (h1 : ρ < 1) (h : StationaryStart P ρ W η)
    (l : ℕ) : HasLaw (fun ω => state (W ω) (η ω) l) (infinitePi (stateLaw ρ)) P := by
  induction l with
  | zero => exact state_start h0 h1 h
  | succ l ih => exact state_next h0 h1 ih

/-- **C2, first statement.** The reverse array. -/
theorem reverseArray : ReverseArrayTarget := by
  intro ρ h0 h1 Ω _ P _ W η h l
  have := stateLaw_probability h0 h1
  let f : ℤ ⊕ Fin l × ℤ → ℤ ⊕ ℕ × ℤ := Sum.map id (Prod.map Fin.val id)
  have inj : Function.Injective f :=
    Function.injective_id.sumMap (Fin.val_injective.prodMap Function.injective_id)
  have e : (fun (s : ℤ ⊕ Fin l × ℤ) ω => state (W ω) (η ω) l (f s)) = fun s ω =>
      Sum.elim (diff (rows (W ω) (η ω) l)) (fun p => backs (W ω) (η ω) p.1 p.2) s := by
    funext s ω
    rcases s with i | ⟨k, i⟩ <;> simp [f, state]
  obtain ⟨a, b⟩ := (joint_iff (X := fun s ω => state (W ω) (η ω) l (f s))).1
    (law_precomp (state_law h0 h1 h l) inj)
  rw [e] at b
  have a' (s) : HasLaw (fun ω => Sum.elim (diff (rows (W ω) (η ω) l))
      (fun p : Fin l × ℤ => backs (W ω) (η ω) p.1 p.2) s) (stateLaw ρ (f s)) P :=
    (congrFun e s : (fun ω => state (W ω) (η ω) l (f s)) = _) ▸ a s
  exact ⟨fun i => a' (.inl i), fun k i => a' (.inr (k, i)), b⟩

/-! ### The mean of the output at zero -/

/-- The mean of an exponential variable. -/
lemma exp_mean {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => x) (expMeasure r) ∧ ∫ x, x ∂expMeasure r = 1 / r := by
  have pos : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
    change ∀ᵐ x ∂volume.withDensity (exponentialPDF r), 0 ≤ x
    rw [ae_withDensity_iff (pdf_measurable r)]
    exact ae_of_all _ fun x hx => not_lt.1 fun h => hx (exponentialPDF_of_neg h)
  have l : ∫⁻ x, ENNReal.ofReal x ∂expMeasure r = ENNReal.ofReal (1 / r) := by
    change ∫⁻ x, ENNReal.ofReal x ∂volume.withDensity (exponentialPDF r) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ (pdf_measurable r) ENNReal.measurable_ofReal]
    have e (x : ℝ) : (exponentialPDF r * fun x => ENNReal.ofReal x) x =
        ENNReal.ofReal (1 / r) * gammaPDF 2 r x := by
      rcases lt_or_ge x 0 with h | h
      · simp [exponentialPDF_of_neg h, gammaPDF_of_neg h]
      · rw [Pi.mul_apply, exponentialPDF_of_nonneg h, gammaPDF_of_nonneg h,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, show Real.Gamma 2 = 1 by simp]
        field_simp
    rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_gammaPDF_eq_one two_pos hr, mul_one]
  have m : AEStronglyMeasurable (fun x : ℝ => x) (expMeasure r) := measurable_id.aestronglyMeasurable
  refine ⟨⟨m, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal pos, l]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae pos m, l, ENNReal.toReal_ofReal (by positivity)]

/-- The edge differences of the layer k. -/
lemma edge_laws [IsProbabilityMeasure P] (h0 : 0 < ρ) (h1 : ρ < 1) (h : StationaryStart P ρ W η)
    (k : ℕ) : TwoRows P (expMeasure ρ) (expMeasure (1 - ρ))
      (fun ω i => rows (W ω) (η ω) (k + 1) i - rows (W ω) (η ω) k i)
      fun ω i => rows (W ω) (η ω) (k + 1) i - rows (W ω) (η ω) k (i + 1) := by
  have := exp_probability h0
  have := exp_probability (sub_pos.2 h1)
  have := exp_probability one_pos
  exact rows_of_joint (edges h0 h1 (state_open h0 h1 (state_law h0 h1 h k)))

lemma add_edge {X Y : Ω → ℝ} {c r : ℝ} (hr : 0 < r) (hX : Integrable X P ∧ ∫ ω, X ω ∂P = c)
    (d : HasLaw (fun ω => Y ω - X ω) (expMeasure r) P) :
    Integrable Y P ∧ ∫ ω, Y ω ∂P = c + 1 / r := by
  have i : Integrable (fun ω => Y ω - X ω) P := d.integrable (exp_mean hr).1
  have e : ∫ ω, Y ω - X ω ∂P = 1 / r := d.integral_eq.trans (exp_mean hr).2
  have s : Y = fun ω => X ω + (Y ω - X ω) := by funext ω; ring
  constructor
  · rw [s]; exact hX.1.add i
  · rw [s, integral_add hX.1 i, hX.2, e]

/-- **C2, second statement.** The mean of the output at zero. -/
theorem outputMean : OutputMeanTarget := by
  intro ρ h0 h1 Ω _ P _ W η h r
  have left (k : ℕ) : Integrable (fun ω => rows (W ω) (η ω) k (-k)) P ∧
      ∫ ω, rows (W ω) (η ω) k (-k) ∂P = k * (1 / (1 - ρ)) := by
    induction k with
    | zero => simp [rows, h.pinned]
    | succ k ih =>
      have d := (edge_laws h0 h1 h k).second (-(k + 1 : ℕ))
      rw [show -((k + 1 : ℕ) : ℤ) + 1 = -k by push_cast; ring] at d
      have := add_edge (sub_pos.2 h1) ih d
      refine ⟨this.1, this.2.trans ?_⟩
      push_cast
      ring
  have right (k : ℕ) : Integrable (fun ω => rows (W ω) (η ω) (r + k) (-r)) P ∧
      ∫ ω, rows (W ω) (η ω) (r + k) (-r) ∂P = r * (1 / (1 - ρ)) + k * (1 / ρ) := by
    induction k with
    | zero => simpa using left r
    | succ k ih =>
      have := add_edge h0 ih ((edge_laws h0 h1 h (r + k)).first (-r))
      refine ⟨this.1, this.2.trans ?_⟩
      push_cast
      ring
  have e : (fun ω => output r (W ω) (η ω) 0) = fun ω => rows (W ω) (η ω) (r + r) (-r) - 4 * r := by
    funext ω
    simp only [output, two_mul, zero_sub]
  rw [e]
  refine ⟨(right r).1.sub (integrable_const _), ?_⟩
  rw [integral_sub (right r).1 (integrable_const _), (right r).2]
  simp only [integral_const, probReal_univ, one_smul]
  ring

end TetrominoDeposition.Goe.ExpLayer
