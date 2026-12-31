/-
Le Chen. The regular event of the slab move holds outside a small mass. Three product weights
bound the shapes with many sticky launches, with an uneven long run, and with a large total
spread.
-/
module

public import TetrominoDeposition.Mix.ShapeWeight
public import TetrominoDeposition.Mix.RunMoments
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Mix

open Graphical Cell

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r M : ℝ}

open Classical in
def unevenWeight (r M : ℝ) (n : ι → ℕ) : ℝ := 1 + M*(if EvenRun r n then 0 else 1)

open Classical in
def spreadWeight (r : ℝ) (n : ι → ℕ) : ℝ :=
  if EvenRun r n then Real.exp (longSpread r n/8 - Fintype.card ι*Real.log siteCost) else 0

omit [DecidableEq ι] in
lemma one_le_uneven (hM : 0 ≤ M) (n : ι → ℕ) : 1 ≤ unevenWeight r M n := by
  unfold unevenWeight
  split_ifs <;> linarith

omit [DecidableEq ι] in
lemma spreadWeight_nonneg (n : ι → ℕ) : 0 ≤ spreadWeight r n := by
  unfold spreadWeight
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma const_bound : RunBound (fun _ : ι → ℕ => Real.exp 1) (Real.exp 1) := by
  intro N
  simp [mul_comm]

lemma uneven_bound [Nonempty ι] (hM : 0 ≤ M) (r : ℝ) :
    RunBound (unevenWeight (ι:=ι) r M) (1 + M*(2*Fintype.card ι*Real.exp (-(r/64)))) := by
  classical
  intro N
  unfold unevenWeight
  rw [sum_add_distrib,← mul_sum]
  have h := mul_le_mul_of_nonneg_left (uneven_sum (ι:=ι) r N) hM
  have e : ∑ _f : Fin N → ι, (1:ℝ) = (Fintype.card ι:ℝ)^N := by simp
  rw [e]
  refine (add_le_add_right (Eq.trans_le ?_ h) _).trans_eq (by ring)
  congr!

lemma spread_bound [Nonempty ι] (hr : 1 ≤ r) : RunBound (spreadWeight (ι:=ι) r) 1 := by
  classical
  intro N
  have hC : 0 < siteCost := zero_lt_one.trans_le one_le_siteCost
  have e (n : ι → ℕ) : spreadWeight r n =
      (if EvenRun r n then Real.exp (longSpread r n/8) else 0) / siteCost^Fintype.card ι := by
    unfold spreadWeight
    rw [Real.exp_sub,Real.exp_natCast_mul,Real.exp_log hC]
    split_ifs <;> simp
  simp only [e]
  rw [← sum_div,div_le_iff₀ (pow_pos hC _)]
  exact (spread_moment hr N).trans_eq (by ring)

variable {L : ℕ} [NeZero L] {α : unitInterval} {h : Time} {q : ℝ}

def regularConst : ℝ := 64 + 8*(5*Real.log siteCost + 1)

lemma log_siteCost : 0 ≤ Real.log siteCost := Real.log_nonneg one_le_siteCost

/-- A shape that is not regular has one of the three weights large. -/
lemma irregular_weight (hM : 0 < M) (σ : Shape (ZMod L))
    (hσ : ¬ RegularShape regularConst (regularConst*q) σ) :
    1 ≤ Real.exp (-(4*(L:ℝ)+1)) * runWeight (fun _ => Real.exp 1) σ +
      1/M * runWeight (unevenWeight (regularConst*q) M) σ +
      Real.exp (-(L:ℝ)) * runWeight (spreadWeight (regularConst*q)) σ := by
  classical
  set r := regularConst*q
  have hℓ := log_siteCost
  have hL : (1:ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have h₁ : 0 ≤ Real.exp (-(4*(L:ℝ)+1)) * runWeight (fun _ => Real.exp 1) σ :=
    mul_nonneg (Real.exp_pos _).le (runWeight_nonneg (fun _ => (Real.exp_pos _).le) σ)
  have h₂ : 0 ≤ 1/M * runWeight (unevenWeight r M) σ := mul_nonneg (by positivity)
    (runWeight_nonneg (fun n => zero_le_one.trans (one_le_uneven hM.le n)) σ)
  have h₃ : 0 ≤ Real.exp (-(L:ℝ)) * runWeight (spreadWeight r) σ :=
    mul_nonneg (Real.exp_pos _).le (runWeight_nonneg spreadWeight_nonneg σ)
  by_cases hm : 4*(L:ℝ) < σ.2.length
  · have : 1 ≤ Real.exp (-(4*(L:ℝ)+1)) * runWeight (fun _ => Real.exp 1) σ := by
      rw [runWeight_exp (fun _ => 1),← Real.exp_add]
      refine Real.one_le_exp ?_
      simp only [List.map_const',List.sum_replicate,nsmul_eq_mul,mul_one]
      linarith
    linarith
  have hm := not_lt.1 hm
  by_cases he : EvenRun r σ.1 ∧ ∀ p ∈ σ.2, EvenRun r p.2
  swap
  · have hw := le_runWeight (one_le_uneven (ι:=ZMod L) (r:=r) hM.le) σ
    have hbad (n : ZMod L → ℕ) (hn : ¬ EvenRun r n) : M ≤ unevenWeight r M n := by
      unfold unevenWeight
      rw [ite_eq_right hn]
      linarith
    have : M ≤ runWeight (unevenWeight r M) σ := by
      by_cases h₀ : EvenRun r σ.1
      · have : ∃ p ∈ σ.2, ¬ EvenRun r p.2 := by
          by_contra! hc
          exact he ⟨h₀,hc⟩
        obtain ⟨p,hp,hn⟩ := this
        exact (hbad _ hn).trans (hw.2 p hp)
      · exact (hbad _ h₀).trans hw.1
    have : 1 ≤ 1/M * runWeight (unevenWeight r M) σ := by
      rw [one_div,← div_eq_inv_mul,one_le_div hM]
      exact this
    linarith
  · set ℓ := Real.log siteCost
    have hΛ : (4:ℝ) ≤ regularConst := by unfold regularConst; linarith
    have hs : regularConst*(L:ℝ)^2 <
        longSpread r σ.1 + (σ.2.map fun p => longSpread r p.2).sum := by
      by_contra! hc
      refine hσ ⟨he,?_,?_⟩
      · rw [ZMod.card]
        exact hc
      · rw [ZMod.card]
        exact hm.trans (mul_le_mul_of_nonneg_right hΛ (by linarith))
    have e₁ : runWeight (spreadWeight r) σ =
        runWeight (fun n => Real.exp (longSpread r n/8 - L*ℓ)) σ := by
      refine runWeight_congr σ ?_ fun p hp => ?_
      · unfold spreadWeight
        rw [ite_eq_left he.1,ZMod.card]
      · unfold spreadWeight
        rw [ite_eq_left (he.2 p hp),ZMod.card]
    have e₂ : ∀ t : List (ZMod L × (ZMod L → ℕ)),
        (t.map fun p => longSpread r p.2/8 - L*ℓ).sum =
          (t.map fun p => longSpread r p.2).sum/8 - t.length*(L*ℓ) := by
      intro t
      induction t with
      | nil => simp
      | cons p t ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
        push_cast
        ring
    have : 1 ≤ Real.exp (-(L:ℝ)) * runWeight (spreadWeight r) σ := by
      rw [e₁,runWeight_exp,← Real.exp_add,e₂]
      refine Real.one_le_exp ?_
      have a₁ : (σ.2.length:ℝ)*(L*ℓ) ≤ 4*L*(L*ℓ) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      have a₂ : (L:ℝ)*ℓ ≤ (L:ℝ)^2*ℓ :=
        mul_le_mul_of_nonneg_right (by nlinarith) hℓ
      have a₃ : (L:ℝ) ≤ (L:ℝ)^2 := by nlinarith
      have a₄ : regularConst*(L:ℝ)^2 = 72*(L:ℝ)^2 + 40*((L:ℝ)^2*ℓ) := by
        unfold regularConst
        ring
      nlinarith
    linarith

/-- **The regular event** of the slab move, for every fraction. -/
theorem regularWindow : RegularWindow := by
  classical
  have hℓ := log_siteCost
  have hΛ : (64:ℝ) ≤ regularConst := by unfold regularConst; linarith
  refine ⟨regularConst,12,by linarith,by norm_num,?_⟩
  intro L _ α h q hh hq
  have hL : (1:ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hα : 0 ≤ (α:ℝ)*h := mul_nonneg α.2.1 h.2
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  set r := regularConst*q
  have hr : 64*q ≤ r := mul_le_mul_of_nonneg_right hΛ (by linarith)
  have hm (σ : Shape (ZMod L)) : 0 ≤ shapeMass α h σ := by
    have h₁ : 0 ≤ 1-(α:ℝ) := sub_nonneg.2 α.2.2
    have h₂ : 0 ≤ (α:ℝ) := α.2.1
    have h₃ : (0:ℝ) ≤ h := h.2
    unfold shapeMass flatMass
    positivity
  let M : ℝ := 1/(2*(L:ℝ)^2*Real.exp (-q))
  have hM : 0 < M := by positivity
  refine Real.tsum_le_of_sum_le (fun σ => Set.indicator_nonneg (fun σ _ => hm σ) σ) fun F => ?_
  have hp (σ : Shape (ZMod L)) :
      {σ | ¬ RegularShape regularConst r σ}.indicator (shapeMass α h) σ ≤
        Real.exp (-(4*(L:ℝ)+1)) * (shapeMass α h σ * runWeight (fun _ => Real.exp 1) σ) +
        1/M * (shapeMass α h σ * runWeight (unevenWeight r M) σ) +
        Real.exp (-(L:ℝ)) * (shapeMass α h σ * runWeight (spreadWeight r) σ) := by
    have w₁ := runWeight_nonneg (fun _ : ZMod L → ℕ => (Real.exp_pos 1).le) σ
    have w₂ := runWeight_nonneg
      (fun n : ZMod L → ℕ => zero_le_one.trans (one_le_uneven (r:=r) hM.le n)) σ
    have w₃ := runWeight_nonneg (spreadWeight_nonneg (ι:=ZMod L) (r:=r)) σ
    have := hm σ
    by_cases hσ : σ ∈ {σ | ¬ RegularShape regularConst r σ}
    · rw [Set.indicator_of_mem hσ]
      have := mul_le_mul_of_nonneg_left (irregular_weight hM σ hσ) (hm σ)
      linarith
    · rw [Set.indicator_of_notMem hσ]
      positivity
  refine (sum_le_sum fun σ _ => hp σ).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  have b₁ := shape_sum (α:=α) (h:=h) (fun _ => (Real.exp_pos 1).le) (Real.exp_pos 1).le
    (const_bound (ι:=ZMod L)) F
  have b₂ := shape_sum (α:=α) (h:=h)
    (fun n => zero_le_one.trans (one_le_uneven (r:=r) hM.le n)) (by positivity)
    (uneven_bound (ι:=ZMod L) hM.le r) F
  have b₃ := shape_sum (α:=α) (h:=h) (spreadWeight_nonneg (ι:=ZMod L) (r:=r)) zero_le_one
    (spread_bound (by linarith)) F
  rw [ZMod.card] at b₂
  have c₁ : Real.exp (-(4*(L:ℝ)+1)) *
      (Real.exp 1*Real.exp (L*((α:ℝ)*h)*(Real.exp 1-1))) ≤ Real.exp (-(L:ℝ)) := by
    rw [← Real.exp_add,← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (L:ℝ)*((α:ℝ)*h)*(Real.exp 1-1) ≤ L*1*2 := by
      have := Real.one_le_exp (zero_le_one' ℝ)
      gcongr
      linarith
    linarith
  have hk : M*(2*L*Real.exp (-(r/64))) ≤ 1/L := by
    have : Real.exp (-(r/64)) ≤ Real.exp (-q) := Real.exp_le_exp.2 (by linarith)
    calc _ ≤ M*(2*L*Real.exp (-q)) := by gcongr
      _ = _ := by
        change 1/(2*(L:ℝ)^2*Real.exp (-q))*(2*L*Real.exp (-q)) = _
        have := Real.exp_pos (-q)
        field_simp
  have hk₀ : 0 ≤ M*(2*L*Real.exp (-(r/64))) := by positivity
  have hk₁ : 1/(L:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hL
  have c₂ : 1/M * ((1 + M*(2*L*Real.exp (-(r/64)))) *
      Real.exp (L*((α:ℝ)*h)*(1 + M*(2*L*Real.exp (-(r/64))) - 1))) ≤
        12*((L:ℝ)^2*Real.exp (-q)) := by
    have d₁ : (L:ℝ)*((α:ℝ)*h)*(1 + M*(2*L*Real.exp (-(r/64))) - 1) ≤ 1 := by
      rw [add_sub_cancel_left]
      calc _ ≤ (L:ℝ)*1*(1/L) := by gcongr
        _ = 1 := by field_simp
    have d₂ := (Real.exp_le_exp.2 d₁).trans he
    have d₃ : 1/M = 2*(L:ℝ)^2*Real.exp (-q) := one_div_one_div _
    calc _ ≤ 1/M*(2*3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (by linarith) d₂ (Real.exp_pos _).le (by norm_num)
      _ = _ := by rw [d₃]; ring
  have c₃ : Real.exp (-(L:ℝ)) * (1*Real.exp (L*((α:ℝ)*h)*(1-1))) = Real.exp (-(L:ℝ)) := by
    simp
  have t₁ := (mul_le_mul_of_nonneg_left b₁ (Real.exp_pos (-(4*(L:ℝ)+1))).le).trans c₁
  have t₂ := (mul_le_mul_of_nonneg_left b₂ (by positivity : 0 ≤ 1/M)).trans c₂
  have t₃ := (mul_le_mul_of_nonneg_left b₃ (Real.exp_pos (-(L:ℝ))).le).trans_eq c₃
  have := Real.exp_pos (-(L:ℝ))
  linarith

end TetrominoDeposition.Mix
