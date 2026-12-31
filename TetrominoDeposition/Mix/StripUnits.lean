/-
Le Chen. The division of a time interval, `Cell.StripDivision`, for heights measured in a unit
d and with a drift κ per unit of time. The constants stay before the fraction, d and κ. On the
sticky clock d is √α and κ is the mean reward of the S marks.
-/
module

public import TetrominoDeposition.Cell.StripDivisionClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix.Units

open Graphical Cell Cell.Chord

/-! ### Statements in units -/

/-- The score of the output zero in units d, slope u, without its drift. -/
def record (d κ : ℝ) (T : Time) (u : ℝ) (x : Counts × Marks) : ℝ :=
  d * recordScore T (u / d) x - κ * T

/-- `Chord.partitionControl` in units. The speed g is per unit of the time of the clocks. -/
def control (d κ : ℝ) (n : Counts) (m : Marks) (g : ℝ → ℝ)
    (a u ν C A R S W W₀ : ℝ) (L s : Time) (j : ℕ) :=
  ∀ x k : ℕ → ℤ, optimalPieces n m (u / d) L s j x k →
    ∃ e : ℕ → ℝ,
      (∑ i ∈ Finset.range j, (1 + e i / W)) ≤ C * A * j ∧
      ∀ i < j,
        let Z := piecePositions n m L ν ((i:Time)*s) (((i+1:ℕ):Time)*s) (x i) (x (i+1)) (k i)
        let I := tiltLoss g a s ((x i:ℝ) - x (i+1)) u
        0 ≤ e i ∧
        (∀ p ∈ Z, |p| ≤ R^4*W₀) ∧ (∀ p ∈ Z, ∀ q ∈ Z, |p-q| ≤ e i) ∧
        I ≤ R^4*S ∧
        d * k i + u * ((x i:ℝ) - x (i+1)) - κ * s ≤ (s:ℝ) * g u - I + C*A*S

/-- `childChanges` in units. -/
def changes (d κ : ℝ) (ρ : Measure Film) (α : unitInterval) (T a l : Time) (u : ℝ)
    (b : Bool) (m z q B R π C S : ℝ) : Prop :=
  let P := ρ.prod ρ
  let D := fun p : Film × Film => tape p.1
  let F := record d κ T u ∘ D
  let Φ := rampTail b m z q
  ∀ (N' : Film × Film → Counts) (B' : Film × Film → Bits),
    MarkedClocks α P N' B' →
    let D' := fun p => (N' p,marks (B' p))
    let F' := record d κ T u ∘ D'
    (∀ᵐ p ∂P, clipRecord 0 a (D p) = clipRecord 0 a (D' p) ∧
      clipRecord (a+l) (T-(a+l)) (D p) = clipRecord (a+l) (T-(a+l)) (D' p)) →
    changeRamp P F (Φ ∘ F) F' (Φ ∘ F') B R π C S

/-! ### Change of units -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d κ : ℝ}

lemma side_units (hd : 0 < d) (b : Bool) (m c x : ℝ) :
    fromMedian b m (d * x - c) = d * fromMedian b ((m + c) / d) x := by
  cases b <;> simp only [fromMedian, ite_true, Bool.false_eq_true, ite_false] <;>
    field_simp <;> ring

lemma ramp_units (hd : 0 < d) (b : Bool) (m z q c x : ℝ) :
    rampTail b m z q (d * x - c) = d * rampTail b ((m + c) / d) (z / d) q x := by
  have h : max (fromMedian b m (d * x - c) - (1-1/q)*z) 0 =
      d * max (fromMedian b ((m + c) / d) x - (1-1/q)*(z/d)) 0 := by
    rw [mul_max_of_nonneg _ _ hd.le, mul_zero, side_units hd]
    congr 1
    rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ hd.ne']
  cases b <;> simp only [rampTail, ite_true, Bool.false_eq_true, ite_false, h, mul_neg]

lemma mass_units (hd : 0 < d) (F : Ω → ℝ) (b : Bool) (m z c : ℝ) :
    sideMass P (fun ω => d * F ω - c) b m z = sideMass P F b ((m + c) / d) (z / d) := by
  simp only [sideMass, side_units hd, div_lt_iff₀' hd]

lemma memLp_units (hd : 0 < d) {G : Ω → ℝ} (h : MemLp (fun ω => d * G ω) 2 P) : MemLp G 2 P := by
  have := h.const_mul d⁻¹
  simpa only [inv_mul_cancel_left₀ hd.ne'] using this

lemma moment_units (hd : 0 < d) {G : Ω → ℝ} {z q π C S : ℝ}
    (h : rampMoment P (fun ω => d * G ω) z q π C S) :
    rampMoment P G (z / d) q π C (S / d) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hd2 : 0 < d ^ 2 := by positivity
  refine ⟨memLp_units hd h1,by simpa [hd.ne'] using h2,?_,?_⟩
  · rw [variance_const_mul] at h3
    refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ h3) hd2
    field_simp
  · simp only [mul_pow, integral_const_mul] at h4
    refine le_of_mul_le_mul_left (h4.trans_eq ?_) hd2
    field_simp

lemma excess_units (hd : 0 < d) {D : Ω → ℝ} {M R π C S : ℝ}
    (h : excessMoments P (fun ω => d * D ω) M R π C S) :
    excessMoments P D (M / d) R π C (S / d) := by
  have hs : {ω | M / d < |D ω|} = {ω | M < |d * D ω|} := by
    ext ω
    simp only [mem_ofPred_eq, abs_mul, abs_of_pos hd, div_lt_iff₀' hd]
  obtain ⟨h1,h2,h3⟩ := h
  have hd2 : 0 < d ^ 2 := by positivity
  simp only [mul_pow, integral_const_mul, abs_mul, abs_of_pos hd] at h1 h2 h3
  unfold excessMoments
  simp only [hs, abs_mul, abs_of_pos hd]
  refine ⟨h1,le_of_mul_le_mul_left (h2.trans_eq ?_) hd2,
    le_of_mul_le_mul_left (h3.trans_eq ?_) hd⟩ <;> field_simp

lemma change_units (hd : 0 < d) {F G F' G' : Ω → ℝ} {c M R π C S : ℝ}
    (h : changeRamp P (fun ω => d * F ω - c) (fun ω => d * G ω)
      (fun ω => d * F' ω - c) (fun ω => d * G' ω) M R π C S) :
    changeRamp P F G F' G' (M / d) R π C (S / d) := by
  obtain ⟨h1,h2,h3⟩ := h
  have hd2 : 0 < d ^ 2 := by positivity
  refine ⟨excess_units hd ?_,excess_units hd ?_,?_⟩
  · convert h1 using 1
    funext ω
    simp only [Pi.sub_apply]
    ring
  · convert h2 using 1
    funext ω
    simp only [Pi.sub_apply]
    ring
  · simp only [← mul_sub, mul_pow, integral_const_mul] at h3
    refine le_of_mul_le_mul_left (h3.trans_eq ?_) hd2
    field_simp

lemma energy_units (D : Ω → Counts × Marks) (G : Counts × Marks → ℝ) (s l : Time) (j n : ℕ) :
    childEnergy P D (fun x => d * G x) s l j n = d ^ 2 * childEnergy P D G s l j n := by
  simp only [childEnergy, childEffect, pieceMean, integral_const_mul, ← mul_sub, mul_pow,
    Finset.mul_sum]

lemma changes_units (hd : 0 < d) {ρ : Measure Film} {α : unitInterval} {T a l : Time} {u : ℝ}
    {b : Bool} {m z q B R π C S : ℝ} (h : changes d κ ρ α T a l u b m z q B R π C S) :
    childChanges ρ α T a l (u / d) b ((m + κ * T) / d) (z / d) q (B / d) R π C (S / d) := by
  intro N' B' hc D' F' he
  have := h N' B' hc he
  refine change_units (c := κ * T) hd ?_
  convert this using 1 <;> funext p <;>
    first | rfl | exact (ramp_units hd _ _ _ _ _ _).symm

/-- The speed of the clocks behind the speed g in units. -/
def back (d κ : ℝ) (g : ℝ → ℝ) (w : ℝ) : ℝ := (g (d * w) + κ) / d

lemma loss_units (hd : 0 < d) {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ} (ha : 0 ≤ a)
    (s X u : ℝ) : tiltLoss (back d κ g) (a / d) s X (u / d) = tiltLoss g a s X u / d := by
  let f := fun x : ℝ => (x + s * κ) / d
  have ho (w : ℝ) : objective (back d κ g) s X (w / d) = f (objective g s X w) := by
    simp only [objective, back, f, mul_div_cancel₀ _ hd.ne']
    field_simp
    ring
  have hi : Icc (-(a / d)) (a / d) = (fun w => w / d) '' Icc (-a) a := by
    ext w
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨w * d,⟨?_,(le_div_iff₀ hd).mp h2⟩,mul_div_cancel_right₀ _ hd.ne'⟩
      rwa [← neg_div, div_le_iff₀ hd] at h1
    · rintro ⟨y,⟨h1,h2⟩,rfl⟩
      exact ⟨by rw [← neg_div]; exact div_le_div_of_nonneg_right h1 hd.le,
        div_le_div_of_nonneg_right h2 hd.le⟩
  have hc : Continuous (objective g s X) := by
    unfold objective
    fun_prop
  have hb : bestValue (back d κ g) (a / d) s X = f (bestValue g a s X) := by
    unfold bestValue
    rw [hi, image_image]
    simp only [ho]
    rw [← image_image f]
    refine (Monotone.map_csInf_of_continuousAt (by fun_prop) ?_ ?_ ?_).symm
    · intro x y h
      exact div_le_div_of_nonneg_right (add_le_add_left h _) hd.le
    · exact (nonempty_Icc.mpr (neg_le_self ha)).image _
    · exact (isCompact_Icc.image hc).bddBelow
  unfold tiltLoss
  rw [ho, hb]
  simp only [f]
  ring

lemma control_units (hd : 0 < d) {n : Counts} {m : Marks} {g : ℝ → ℝ} (hg : Continuous g)
    {a u ν C A R S W W₀ : ℝ} (ha : 0 ≤ a) {L s : Time} {j : ℕ}
    (h : control d κ n m g a u ν C A R S W W₀ L s j) :
    partitionControl n m (back d κ g) (a / d) (u / d) ν C A R (S / d) W W₀ L s j := by
  intro x k hk
  obtain ⟨e,h1,h2⟩ := h x k hk
  refine ⟨e,h1,fun i hi => ?_⟩
  obtain ⟨h3,h4,h5,h6,h7⟩ := h2 i hi
  refine ⟨h3,h4,h5,?_,?_⟩
  · rw [loss_units hd hg ha, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h6 hd.le
  · rw [loss_units hd hg ha]
    refine le_of_mul_le_mul_left ?_ hd
    simp only [piecePay, back, mul_div_cancel₀ _ hd.ne']
    field_simp
    linarith

/-- **`Cell.StripDivision` in any unit d and with any drift κ.** The constant C and the threshold
of H do not depend on the fraction, on d or on κ. -/
theorem strip_division : ∀ D₀ C₀ : ℝ, 1 ≤ D₀ → 1 ≤ C₀ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ H : ℝ in atTop,
      let A := base H
      let R := periodRatio H
      ∀ (j n W L K : ℕ) (T s l : Time),
        0 < T → 0 < j → 0 < n → (j:Time)*s = T → (n:Time)*l = s →
        (n:ℝ) = A^2000 → (j:ℝ)*n ≤ R →
        A^300 ≤ 2*(L:ℝ)+1 → (K:ℝ) ≤ R^10 →
        ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
          MarkedClocks α ρ frames flags →
          ∀ (d κ : ℝ) (g : ℝ → ℝ) (r u ν : ℝ) (b : Bool) (m z q π S S₁ M w₀ w₁ : ℝ),
            let B := A^2*S₁
            let Y := record d κ T u ∘ tape
            let G := rampTail b m z q ∘ record d κ T u
            let X := G ∘ tape
            let t := fun i : ℕ => (i:Time)*s
            let a := fun i (k : ℕ) => t i + (k:Time)*l
            0 < d → Continuous g → 0 ≤ r →
            0 < z → 8 ≤ q → 0 < π → 0 < S → 0 < S₁ →
            B ≤ 2*S → (j:ℝ)*n*S₁^2 ≤ 4*S^2 → M < z/q →
            0 < w₁ → w₁ ≤ W → 0 ≤ w₀ → R^4*w₀ < (K:ℝ)*W →
            rampMoment ρ X z q π D₀ S →
            sideMass ρ Y b m ((1-2/q)*z) ≤ D₀*π →
            sideMass ρ Y b m ((1-3/q)*z) ≤ D₀*π →
            (∀ i < j, changes d κ ρ α T (t i) s u b m z q M R π D₀ S) →
            (∀ i < j, ∀ k < n, changes d κ ρ α T (a i k) l u b m z q B R π D₀ S) →
            (∀ x ∈ shifts L,
              let Z := fun i => G ∘ slideRecord (t i) s (x*(W:ℤ)) ∘ tape
              (∑ i ∈ Finset.range j, ∫ f, (X f - Z i f)^2 ∂ρ) ≤
                D₀*A^(-(590:ℝ))*S^2*π) →
            (∃ F : Set Film, MeasurableSet F ∧ ρ.real F ≤ R^(-(12000:ℝ))*π ∧
              ∀ f ∉ F, control d κ (frames f) (marks (flags f)) g r u ν
                C₀ A R S₁ w₁ w₀ T l (j*n)) →
            childEnergy ρ tape G s l j n ≤ C*A^(-(10:ℝ))*π*S^2 := by
  intro D₀ C₀ hD hC
  obtain ⟨C,hC1,hH⟩ := stripDivision D₀ C₀ hD hC
  refine ⟨C,hC1,?_⟩
  filter_upwards [hH] with H hH
  intro A R j n W L K T s l hT hj hn hs hl hnA hR hL hK α ρ _ hc d κ g r u ν b m z q π S S₁ M
    w₀ w₁ B Y G X t a hd hg hr hz hq hπ hS hS₁ hB hjn hM hw₁ hW hw₀ hKW hmom hm2 hm3 hpar hchi
    hsh hctl
  have hd2 : 0 < d ^ 2 := by positivity
  let G' := rampTail b ((m + κ * T) / d) (z / d) q ∘ recordScore T (u / d)
  have hG : G = fun x => d * G' x := by
    funext x
    exact ramp_units hd b m z q (κ * T) _
  suffices key : childEnergy ρ tape G' s l j n ≤ C*A^(-(10:ℝ))*π*(S/d)^2 by
    rw [hG, energy_units]
    refine (mul_le_mul_of_nonneg_left key hd2.le).trans_eq ?_
    field_simp
  refine hH j n W L K T s l hT hj hn hs hl hnA hR hL hK α ρ hc (back d κ g) (r / d) (u / d)
    ν b ((m + κ * T) / d) (z / d) q π (S / d) (S₁ / d) (M / d) w₀ w₁ (div_pos hz hd) hq hπ
    (div_pos hS hd) (div_pos hS₁ hd) ?_ ?_ ?_ hw₁ hW hw₀ hKW ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hB hd.le
  · rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hjn hd2.le
  · rw [div_right_comm]
    exact div_lt_div_of_pos_right hM hd
  · refine moment_units hd ?_
    have : X = fun f => d * (G' ∘ tape) f := by
      funext f
      exact congrFun hG _
    rwa [this] at hmom
  · rw [← mul_div_assoc, ← mass_units hd]
    exact hm2
  · rw [← mul_div_assoc, ← mass_units hd]
    exact hm3
  · exact fun i hi => changes_units hd (hpar i hi)
  · intro i hi k hk
    rw [← mul_div_assoc]
    exact changes_units hd (hchi i hi k hk)
  · intro x hx
    have := hsh x hx
    simp only [X, hG, comp_apply, ← mul_sub, mul_pow, integral_const_mul,
      ← Finset.mul_sum] at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) hd2
    field_simp
    rfl
  · obtain ⟨F,h1,h2,h3⟩ := hctl
    exact ⟨F,h1,h2,fun f hf => control_units hd hg hr (h3 f hf)⟩

end TetrominoDeposition.Mix.Units
