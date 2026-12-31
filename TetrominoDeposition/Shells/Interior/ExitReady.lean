/-
Le Chen. Cylinder exit comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.ExitScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ D d C u ε T l : ℝ} {k : ℕ}

/-- Deterministic conditions on all the pieces of a fixed subdivision. -/
structure ExitReady (S : Scales) (F : Shape) (D d C u ε T l : ℝ) (k : ℕ) : Prop where
  bounds : ExitBounds F D d ε (exitError S D C u k) (S.B T) (S.W T) l
  base : S.t₀ ≤ l
  short : l ≤ T
  cone : 2*D*S.W T ≤ F.q*l
  long : C*(u + Real.log (2+T/l) + Real.log (2+D))^k ≤ l

lemma exit_ready (h : S.Physical v) (hf : F.Valid S v B₀)
    (hd : 0 < d) (hD : d < D) (hu : 1 ≤ u) (hC : 1 ≤ C)
    (he : ε ∈ Ioo (0:ℝ) (1/4))
    (hε : ∀ e : ℝ, e ≤ 1 → (2*D+d)*e ≤ 2*D → (1+ε)*e ≤ 1-5*ε)
    (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ExitReady S F D d C u ε T (T/n) k := by
  let E := exitError S D C u k
  have hE : 0 < E := exit_error_pos h (hd.trans hD) hu hC
  filter_upwards [eventually_gt_atTop 0,exit_ratio h (1/d),exit_ratio h ((E*F.C/ε)/d)]
    with n hn hn₁ hn₂
  have hh := exit_div hn
  filter_upwards [hh.eventually (eventually_ge_atTop S.t₀),
    hh.eventually (eventually_ge_atTop (C*(u + Real.log (2+n) + Real.log (2+D))^k)),
    exit_cone h (hd.trans hD) hf.q_pos hn, hh.eventually hf.linear,
    eventually_gt_atTop (0:ℝ)] with T ht hl hq hlin hT
  have ht' : 0 < T/n := by positivity
  have hlt := div_le_self hT.le (by exact_mod_cast hn : (1:ℝ) ≤ n)
  refine ⟨⟨hD,hd,power_width_pos h hT,h.pos T hT,hE,he.1,he.2,hε,?_⟩,ht,hlt,hq,?_⟩
  · have h₁ : 1 ≤ d*(S.B T/S.B (T/n)) :=
      (div_le_iff₀' hd).mp (hn₁ T ht)
    have h₂ : E*F.C ≤ ε*(d*(S.B T/S.B (T/n))) :=
      (div_le_iff₀' he.1).mp ((div_le_iff₀' hd).mp (hn₂ T ht))
    intro s x hs hsl hx
    exact exit_gain h hf hd he.1 hE ht' hlt h₁ h₂ hlin hs hsl hx
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ hT.ne']
  exact hl

lemma ExitReady.allow (hr : ExitReady S F D d C u ε T l k)
    (h : S.Physical v) (hu : 1 ≤ u) (hC : 1 ≤ C)
    {y : ℝ} {i j : ℤ} (hi : |(i:ℝ)-y| ≤ D*S.W T) :
    C*(allowance S T y u l i j)^k ≤ l := by
  have ht := (h.t₀_ge.trans hr.base).trans hr.short
  have hT := zero_lt_one.trans_le ht
  have hw := power_width_pos h hT
  have hl := zero_lt_one.trans_le (h.t₀_ge.trans hr.base)
  have hp := div_nonneg (le_min (abs_nonneg ((i:ℝ)-y)) (abs_nonneg ((j:ℝ)-y))) hw.le
  have h₁ := Real.log_nonneg (show 1 ≤ 2+T/l by linarith [div_pos hT hl])
  have h₂ := Real.log_nonneg (show 1 ≤ 2 + min |(i:ℝ)-y| |(j:ℝ)-y| / S.W T by linarith)
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ?_ ?_ k) (zero_le_one.trans hC)) hr.long
  all_goals unfold allowance Scales.errW
  all_goals rw [max_eq_right (h.t₀_ge.trans hr.base),max_eq_right (hr.base.trans hr.short)]
  · linarith
  exact add_le_add_right (Real.log_le_log (by linarith)
    (add_le_add_right ((div_le_iff₀ hw).mpr ((min_le_left _ _).trans hi)) _)) _

end TetrominoDeposition.Shells.Interior
