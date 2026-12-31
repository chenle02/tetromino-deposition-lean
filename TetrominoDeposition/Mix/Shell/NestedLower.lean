/-
Le Chen. **L:mix-nesting, the lower bound of E:mix-59.** A path in the window of T is divided
at the ends of the shells. The errors of the pieces decay like a power of their durations, so
that they add up to a multiple of the error at the duration of the path. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Charges
public import TetrominoDeposition.Mix.Shell.Rescale
import TetrominoDeposition.Mix.Shell.Windows
import TetrominoDeposition.Shells.Variables.SumLower
import TetrominoDeposition.Shells.Variables.TotalLower
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Cell (AxisZ)
open Shells (History Layer ZeroOption RegularAxis IsLayer time)
open Shells.Variables (Band Box span inner left right radius level toll toll_mono divide
  totalCharge totalCharge_ge time_mono box_first)

universe v
variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {A : ℝ → ℝ}
  {t₀ a K qs lam ε C G κ W Z r T ρ Λ : ℝ} {k : ℕ} {Y : AxisZ}

lemma span_ge (I : Band) : 1 ≤ span I := one_le_pow₀ one_le_two

/-- A shell that meets the window is not longer than the window. -/
lemma span_window {I : Band} {b d : Layer} (hi : InShell X I b d) {U : ℝ} (hU : 1 ≤ U)
    (h1 : -U ≤ X.α * time b) (h2 : X.α * time d ≤ U) : span I ≤ U := by
  have h3 := mul_lt_mul_of_pos_left hi.2.2 X.pos
  have h4 := hi.1
  have h5 := hi.2.1
  unfold Shells.Variables.left at h4
  unfold Shells.Variables.right at h5
  unfold Shells.Variables.inner at h4 h5
  by_cases h0 : I.2 = 0
  · have : span I = 1 := by simp [Shells.Variables.span, Shells.Variables.level, h0,
      Shells.Variables.radius]
    rwa [this]
  · rw [ite_eq_right h0] at h4 h5
    split_ifs at h4 h5 <;> linarith

/-- The factor of the error of one piece. The first part serves the pieces in the shells, the second
the pieces of duration zero, for a slope with 2 lam + 2 ≤ Λ. -/
def leafFactor (t₀ a K C κ W Λ : ℝ) (k : ℕ) : ℝ :=
  C * (t₀ ^ a * K * W) * budgetFactor κ W ^ k + Λ * (t₀ ^ a * K * W ^ a)

/-- E:mix-57 with the budgets V_s gives the bound that the sum uses. -/
lemma leaf_bound (sl : Slow A t₀) (g : Grows A t₀ a K) (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hκ : 0 < κ)
    (hk : κ * k ≤ a / 2) (hW : 1 ≤ W) (hZ : 1 ≤ Z) (hr : 1 ≤ r) (hT : t₀ ≤ T) (hρ : 1 ≤ ρ)
    (H : ∀ I, ShellBound X A t₀ qs lam ε C G k I (shellAllowance κ Z r (span I)) Y) :
    LeafBound X lam ε (leafFactor t₀ a K C κ W Λ k * (A T *
      (shellAllowance κ Z r T + Real.log (2 + ρ)) ^ k)) (W * T) (a / 4) (-(W * max T r))
      (W * max T r) (W * T) ((ρ - 1) * A T ^ 2) Y := by
  intro I l hv hi h1 h2 h3 box
  have t1 := g.first
  have low := (H I).lower l hv hi
  dsimp only at low
  simp only [costBudget, sub_zero] at low
  refine le_trans (sub_le_sub_left ?_ _) low
  have hU : 1 ≤ W * max T r := one_le_mul_of_one_le_of_one_le hW (hr.trans (le_max_right _ _))
  have w0 : 0 ≤ min |(l.start:ℝ)| |(l.finish:ℝ)| := le_min (abs_nonneg _) (abs_nonneg _)
  refine (error_price sl g hC hκ hk hW hZ hr hT (span_ge I) (shell_length hi).2 h3
    (span_window hi hU h1 h2) hρ w0 (min_le_of_left_le (box_first hv box))).trans ?_
  have VT := allowance_ge hκ hZ (by linarith : 0 < r) (by linarith : 0 < T)
  have l3 : 0 ≤ Real.log (2 + ρ) := Real.log_nonneg (by linarith)
  have AT := g.one T hT
  have K1 := g.const
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (sq_nonneg _)
  exact le_add_of_nonneg_right (by positivity)

/-- The constant of the lower bound. -/
def nestedFactor (t₀ a K C κ W Λ : ℝ) (k : ℕ) : ℝ :=
  leafFactor t₀ a K C κ W Λ k * totalCharge (a / 4)

lemma nestedFactor_ge (g : Grows A t₀ a K) (hC : 1 ≤ C) (hΛ : 0 ≤ Λ) (hκ : 0 < κ) (hW : 1 ≤ W) :
    1 ≤ nestedFactor t₀ a K C κ W Λ k := by
  have t1 := g.first
  have ha := g.exponent
  have K1 := g.const
  have h1 : 1 ≤ C * (t₀ ^ a * K * W) * budgetFactor κ W ^ k :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow t1 ha.le) K1) hW)) (one_le_pow₀ (budgetFactor_ge hκ hW))
  refine one_le_mul_of_one_le_of_one_le (h1.trans (le_add_of_nonneg_right (by positivity))) ?_
  exact totalCharge_ge (by positivity)

/-- **The first line of E:mix-59** for one field, every option at zero and every T from t₀ on. -/
theorem nested_lower (hY : RegularAxis Y) (sl : Slow A t₀) (g : Grows A t₀ a K) (hl : 0 ≤ lam)
    (hΛ : 2 * lam + 2 ≤ Λ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hk : κ * k ≤ a / 2) (hW : 1 ≤ W) (hZ : 1 ≤ Z) (hr : 1 ≤ r) (hT : t₀ ≤ T)
    (H : ∀ I, ShellBound X A t₀ qs lam ε C G k I (shellAllowance κ Z r (span I)) Y)
    (o : ZeroOption) (p : History) (hp : p.Valid Y o) (hw : InWindow X W T r p.first p.last)
    (hρ : 1 ≤ ρ) (box : p.Confined o {i | |(i:ℝ)| ≤ (ρ - 1) * A T ^ 2}) :
    (1 - ε) * costShape X lam (ageBetween X p.first p.last) ((p.finish:ℝ) - p.start) -
      nestedFactor t₀ a K C κ W Λ k * A T * (shellAllowance κ Z r T + Real.log (2 + ρ)) ^ k *
        (max (ageBetween X p.first p.last) 1 / T) ^ (a / 4) ≤ historyCost X p := by
  have t1 := g.first
  have ha := g.exponent
  have K1 := g.const
  have T0 : 0 < T := by linarith
  have T1 : 1 ≤ W * T := one_le_mul_of_one_le_of_one_le hW (t1.trans hT)
  have γ0 : 0 < a / 4 := by positivity
  have VT := allowance_ge hκ hZ (by linarith : 0 < r) T0
  have l3 : 0 ≤ Real.log (2 + ρ) := Real.log_nonneg (by linarith)
  have AT := g.one T hT
  have B1 := budgetFactor_ge hκ hW
  have L1 : 1 ≤ (shellAllowance κ Z r T + Real.log (2 + ρ)) ^ k := one_le_pow₀ (by linarith)
  have Λ0 : 0 ≤ Λ := by linarith
  have leaf := leaf_bound sl g hC Λ0 hκ hk hW hZ hr hT hρ H
  set L := (shellAllowance κ Z r T + Real.log (2 + ρ)) ^ k
  have F0 : 0 ≤ leafFactor t₀ a K C κ W Λ k := by unfold leafFactor; positivity
  have E0 : 0 ≤ leafFactor t₀ a K C κ W Λ k * (A T * L) := by positivity
  have point : 2 * lam + 2 ≤
      leafFactor t₀ a K C κ W Λ k * (A T * L) * toll (W * T) (a / 4) 0 ^ 2 := by
    have h1 := point_price g hT hW
    have h2 : Λ * (t₀ ^ a * K * W ^ a) ≤ leafFactor t₀ a K C κ W Λ k :=
      le_add_of_nonneg_left (by positivity)
    calc 2 * lam + 2 ≤ Λ * 1 := by linarith
      _ ≤ Λ * ((t₀ ^ a * K * W ^ a) * A T * toll (W * T) (a / 4) 0 ^ 2) := by gcongr
      _ = Λ * (t₀ ^ a * K * W ^ a) * (A T * 1) * toll (W * T) (a / 4) 0 ^ 2 := by ring
      _ ≤ _ := by gcongr
  have e : X.α * time p.last - X.α * time p.first = ageBetween X p.first p.last :=
    (mul_sub _ _ _).symm
  obtain ⟨w, part, hw'⟩ := divide T1 γ0 (rescale_layer X.α hp.1) (rescale_layer X.α hp.2.1)
    (rescale_mono X.pos hp.2.2.1) (by rw [time_rescale, time_rescale, e]; exact hw.2.2)
  have sum := sum_pieces hY hl hε hε' (by linarith) γ0 E0 point
    (fun I l h1 h2 h3 h4 h5 h6 => leaf I l h1 h2 h3 h4 (h5.trans hw.2.2) h6) part hp
    (rescale_back X.pos.ne' _).symm (rescale_back X.pos.ne' _).symm hw.1 hw.2.1
    (by rw [time_rescale, time_rescale, e]) box
  refine le_trans (sub_le_sub_left ?_ _) sum
  set h := ageBetween X p.first p.last
  have q0 : 0 ≤ toll (W * T) (a / 4) h := by unfold Shells.Variables.toll; positivity
  have q1 : toll (W * T) (a / 4) h ≤ (max h 1 / T) ^ (a / 4) := by
    unfold Shells.Variables.toll
    rw [max_comm]
    refine Real.rpow_le_rpow (by positivity) ?_ γ0.le
    exact div_le_div_of_nonneg_left (by positivity) T0 (le_mul_of_one_le_left T0.le hW)
  have c0 : 0 ≤ totalCharge (a / 4) := zero_le_one.trans (totalCharge_ge γ0)
  calc leafFactor t₀ a K C κ W Λ k * (A T * L) * toll (W * T) (a / 4) h * w
      ≤ leafFactor t₀ a K C κ W Λ k * (A T * L) * (max h 1 / T) ^ (a / 4) *
          totalCharge (a / 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left q1 E0) hw' (part.nonneg (by linarith))
          (mul_nonneg E0 (q0.trans q1))
    _ = _ := by unfold nestedFactor; ring

/-- **The first line of E:mix-59, with uniform constants.** The exponent a and the first cutoff age
come first. The largest κ depends on the exponent k, and the constant M on the constants of the
shells, on κ and on the window factor W, not on Z, the radius r, the age T, the space or the
fraction. -/
theorem uniform_lower (hr : UniformPowerRatio.{v}) (hl : UniformSupportLines.{v}) :
    ∃ a t₁ : ℝ, 0 < a ∧ 1 ≤ t₁ ∧ ∀ (t₀ ε rs C : ℝ) (k : ℕ), 1 ≤ t₀ → 0 < ε → ε < 1 / 4 →
      t₀ ≤ rs → t₁ ≤ rs → 1 ≤ C → ∀ κ W : ℝ, 0 < κ → κ * k ≤ a / 2 → 1 ≤ W →
        ∃ M : ℝ, 1 ≤ M ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ),
          ScaleFrom X t₀ A → ∀ lam : ℝ, Supports X (A rs ^ 2 / rs) lam → ∀ Y : AxisZ,
            RegularAxis Y → ∀ G Z r T : ℝ, 1 ≤ Z → 1 ≤ r → t₀ ≤ T →
              (∀ I, ShellBound X A t₀ (A rs ^ 2 / rs) lam ε C G k I
                (shellAllowance κ Z r (span I)) Y) →
              ∀ (o : ZeroOption) (p : History), p.Valid Y o → InWindow X W T r p.first p.last →
                ∀ ρ : ℝ, 1 ≤ ρ → p.Confined o {i | |(i:ℝ)| ≤ (ρ - 1) * A T ^ 2} →
                  let h := ageBetween X p.first p.last
                  (1 - ε) * costShape X lam h ((p.finish:ℝ) - p.start) -
                    M * A T * (shellAllowance κ Z r T + Real.log (2 + ρ)) ^ k *
                      (max h 1 / T) ^ (a / 4) ≤ historyCost X p := by
  obtain ⟨a, ha, grow⟩ := uniform_grows hr
  obtain ⟨_, Cl, t₁, _, _, hCl, ht₁, -, hl⟩ := hl
  refine ⟨a, t₁, ha, ht₁, fun t₀ ε rs C k h0 h1 h2 h3 h4 hC κ W hκ hk hW => ?_⟩
  obtain ⟨K, hK, grow⟩ := grow t₀ h0
  have g₀ : Grows (fun s => s ^ a) t₀ a K :=
    ⟨h0, ha, hK, fun s hs => Real.one_le_rpow (h0.trans hs) ha.le,
      fun s hs t _ hst => Real.rpow_le_rpow (by linarith [mem_Ici.1 hs]) hst ha.le,
      fun s t hs hst => by
        have s0 : 0 < s := by linarith
        rw [Real.div_rpow (by linarith) s0.le, div_mul_cancel₀ _ (by positivity)]
        exact le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hK⟩
  refine ⟨nestedFactor t₀ a K C κ W (2 * Cl + 2) k,
    nestedFactor_ge g₀ hC (by linarith) hκ hW, ?_⟩
  intro S _ X A hA lam hlam Y hY G Z r T hZ hr' hT H o p hp hw ρ hρ box
  have hB := hA rs h3
  obtain ⟨⟨l0, l1⟩, -⟩ := hl S X rs (A rs) lam h4 hB hlam
  have l2 : lam ≤ Cl := l1.trans (div_le_self (by linarith) hB.1)
  exact nested_lower hY (scale_slow h0 hA) (grow S X A hA) l0.le (by linarith) h1.le (by linarith)
    (by linarith) hκ hk hW hZ hr' hT H o p hp hw hρ box

end TetrominoDeposition.Mix.Shell
