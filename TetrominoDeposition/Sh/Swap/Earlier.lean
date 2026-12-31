/- Le Chen. J1–J3. A changed smaller radius preserves both tests at a larger protected radius. -/
module

public import TetrominoDeposition.Sh.Swap.Tests
public import TetrominoDeposition.Exchange.OptionsScales

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Trial

variable {t : Trial} {R : Type} [MeasurableSpace R] {κ : Measure R}
  {c : Changes R} {C p : ℝ} {j i b : ℕ} {x y : Pairs} {G : Set Pairs}

lemma attempts_iff (hg : t.B.Geometry) (hU : t.B.ShellInput t.M)
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hc : ChangesAt t.B t.M t.n κ c C) (hj : j ∈ t.indices) (hd : t.covers j)
    (hx : t.InteriorCuts x) (h₁ : ∀ᵐ a ∂κ, t.exactAt c j x a)
    (h₂ : ∀ᵐ a ∂κ, t.exactAt c j y a)
    (hf : ∀ v, (t.patch j).fill x v = (t.patch j).fill y v)
    (hi : x ∈ t.inner j ↔ y ∈ t.inner j) :
    x ∈ t.attempt κ c p b j ↔ y ∈ t.attempt κ c p b j := by
  refine and_congr (and_congr (shell_reads hg hU op hd hf hi) (guard_reads hg op hd hf b)) ?_
  suffices κ {a | (x,a) ∈ t.passes c b j} = κ {a | (y,a) ∈ t.passes c b j} from
    iff_of_eq (congrArg (ENNReal.ofReal (p/2) ≤ ·) this)
  apply measure_congr
  filter_upwards [h₁,h₂] with a ha ha'
  obtain ⟨_,H⟩ := (hc j hj).1
  have hf' : ∀ v, (t.patch j).fill (t.change c j x a) v =
      (t.patch j).fill (t.change c j y a) v := by
    rw [ha.1,ha'.1]
    exact Radii.change_outside t.M.translates op (by unfold radius; positivity)
      (show t.B.h < 1/2 by linarith [hg.2.2.1.2]) (sq_nonneg _) H hf a
  refine and_congr (safe_reads hf') (and_congr (guard_reads hg op hd hf' b) ?_)
  refine forall_congr' fun k => ?_
  have h := arrays_off op hx hg hf k
  have h' := arrays_off op (show t.InteriorCuts (t.change c j x a) from hx) hg hf' k
  simp only [Arrays,h.1,h.2,h'.1,h'.2]

lemma contain {g : ℝ → ℝ} (hp : t.B.S.Physical g) (hg : t.B.Geometry)
    (hb : 2 / (2:ℝ)^b ≤ t.B.h) (hi : j+b ≤ i) : t.outerBox j ≤ t.B.hole i := by
  have h2 : radius j * 2^b ≤ radius i := by
    unfold radius
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hi
  have hr : 0 < radius j := by unfold radius; positivity
  have h3 : radius j ≤ radius i := pow_le_pow_right₀ (by norm_num) (by omega : j ≤ i)
  have hw := mul_le_mul_of_nonneg_left (width_mono hp hr h3) (by linarith [hg.1] : 0 ≤ t.B.D)
  intro p
  unfold outerBox Setting.hole Match.hole
  by_cases h : |(p.1 : ℝ)| ≤ t.B.D * t.B.S.W (radius j)
  · rw [ite_eq_left h,ite_eq_left (h.trans hw)]
    apply Real.toNNReal_le_toNNReal
    calc
      _ ≤ (t.B.h * 2^b) * radius j :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hb) hr.le
      _ = t.B.h * (radius j * 2^b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hg.2.2.1.1.le
  rw [ite_eq_right h]; exact zero_le

lemma earlier {g : ℝ → ℝ} (hp : t.B.S.Physical g) (hg : t.B.Geometry)
    (hU : t.B.ShellInput t.M) (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hc : ChangesAt t.B t.M t.n κ c C) (hb : 2 / (2:ℝ)^b ≤ t.B.h)
    (hd : ∀ i ∈ t.indices, t.covers i) (hj : j ∈ t.indices)
    (hx : t.InteriorCuts x) {a : R} (ha : t.exactAt c j x a)
    (gx : x ∈ t.guard b j) (gy : t.change c j x a ∈ t.guard b j)
    (hi : i ∈ t.indices) (hji : j+b ≤ i)
    (h₁ : ∀ᵐ v ∂κ, t.exactAt c i x v) (h₂ : ∀ᵐ v ∂κ, t.exactAt c i (t.change c j x a) v) :
    (t.change c j x a ∈ t.success i ↔ x ∈ t.success i) ∧
    (t.change c j x a ∈ t.attempt κ c p b i ↔ x ∈ t.attempt κ c p b i) := by
  obtain ⟨_,H⟩ := (hc j hj).1
  have hf : ∀ v, (t.patch i).fill x v = (t.patch i).fill (t.change c j x a) v := by
    rw [ha.1]
    exact Radii.output_fills t.M.translates op H (sq_nonneg _) (contain hp hg hb hji) (x,a)
  rw [guard_eq] at gx gy
  have he : x ∈ t.inner i ↔ t.change c j x a ∈ t.inner i := by
    refine Radii.inside_kept (hd j hj).1 (J := t.higher b j) ⟨hi,hji⟩
      (Radii.view_regular t.M.translates t.T x) (Radii.view_regular t.M.translates t.T _)
      (fun k r q hr => ?_) gx gy
    rw [ha.1]
    exact (Radii.output_far t.M.translates H (x,a) k fun h => hr ⟨h.1,h.2.1⟩).symm
  exact ⟨(and_congr he (safe_reads hf)).symm,
    (attempts_iff hg hU op hc hi (hd i hi) hx h₁ h₂ hf he).symm⟩

end Trial

end TetrominoDeposition.Sh.Swap
