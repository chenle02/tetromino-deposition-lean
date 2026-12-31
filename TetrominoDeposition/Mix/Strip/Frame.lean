/-
Le Chen. L:mix-a71: the units of a diagram. One age is fixed at which the
dual cost is cut, so that the shape Φ of the least cost and the constants are common to all
fractions. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Strip.Film
public import TetrominoDeposition.Mix.ScaleTarget
public import TetrominoDeposition.Mix.PowerRatioTarget
import TetrominoDeposition.Mix.Interior.Shape
import TetrominoDeposition.Mix.FreeScores.Reduce
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Strip

open Ages (Diagram)
open Shells.Dual (phi)
open Shells.Variables (kappa)

universe v

/-- The free speed in physical time is bounded. -/
lemma speed_abs {S : Type v} [MeasurableSpace S] (X : Diagram S) :
    |rawSpeed X| ≤ 96*Real.exp 1 := by
  have h := Cell.speed_bounds (Cell.cell_inputs X.clocks) .output 0
  rw [abs_zero,add_zero,mul_one] at h
  exact abs_le.2 ⟨by have := Real.exp_pos 1; have := h.1; change _ ≤ rawSpeed X
                     have h1 : (1:ℝ) ≤ rawSpeed X := h.1
                     linarith,h.2⟩

/-- The velocity A² / t of the scale decreases like a power, from the age t₂ on. -/
lemma velocity_power {a b R t₂ t A B q : ℝ} (ht₂ : 0 < t₂) (ht : t₂ ≤ t)
    (hab : a ≤ 1-2*b) (hB : 0 < B) (hA : 0 ≤ A)
    (h : A/B ≤ R*(t/t₂)^b) (hq : B^2/t₂ ≤ 2*q) :
    A^2 ≤ 2*R^2*(t/t₂)^(-a)*(q*t) := by
  have ht₀ : 0 < t := ht₂.trans_le ht
  let y := t/t₂
  have hy : 1 ≤ y := (one_le_div ht₂).2 ht
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have h4 : A ≤ R*y^b*B := (div_le_iff₀ hB).1 h
  have e : (y^b)^2 = y*y^(-(1-2*b)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hy₀.le]
    nth_rewrite 2 [← Real.rpow_one y]
    rw [← Real.rpow_add hy₀]
    congr 1
    push_cast
    ring
  have hp : y^(-(1-2*b)) ≤ y^(-a) := Real.rpow_le_rpow_of_exponent_le hy (by linarith)
  have hP : 0 ≤ y^(-a) := (Real.rpow_pos_of_pos hy₀ _).le
  have hBq : B^2*y ≤ 2*q*t := by
    have := mul_le_mul_of_nonneg_right hq ht₀.le
    refine le_of_eq_of_le ?_ this
    simp only [y]
    field_simp
  calc A^2 ≤ (R*y^b*B)^2 := pow_le_pow_left₀ hA h4 2
    _ = R^2*y^(-(1-2*b))*(B^2*y) := by rw [mul_pow,mul_pow,e]; ring
    _ ≤ R^2*y^(-a)*(2*q*t) := mul_le_mul (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) hBq
        (by positivity) (mul_nonneg (sq_nonneg _) hP)
    _ = _ := by ring

/-- A scale that grows, and at most like the square root of the age, is continuous. -/
lemma scale_steady {A₀ : ℝ → ℝ} {t₂ : ℝ} (ht₂ : 1 ≤ t₂)
    (hmono : ∀ s t, t₂ ≤ s → s ≤ t → A₀ s ≤ A₀ t) (hle : ∀ s, t₂ ≤ s → A₀ s ≤ Real.sqrt s)
    (hpos : ∀ s, t₂ ≤ s → 0 < A₀ s)
    (hr : ∀ s t, t₂ ≤ s → s ≤ t → A₀ t/A₀ s ≤ Real.sqrt (t/s)) :
    Continuous fun s => A₀ (max s t₂) := by
  have key : ∀ s t, t₂ ≤ s → s ≤ t → A₀ t ≤ A₀ s+(t-s) := by
    intro s t hs hst
    have hs₀ : 0 < s := by linarith
    have hs₁ : 1 ≤ s := ht₂.trans hs
    have h1 := (div_le_iff₀ (hpos s hs)).1 (hr s t hs hst)
    have hy : 1 ≤ t/s := (one_le_div hs₀).2 hst
    have h2 : Real.sqrt (t/s) ≤ t/s := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h3 : A₀ s ≤ s := (hle s hs).trans (by
      rw [Real.sqrt_le_left hs₀.le]
      nlinarith)
    have h4 : 0 ≤ t/s-1 := by linarith
    have h5 : (t/s-1)*s = t-s := by field_simp
    have h6 := mul_le_mul_of_nonneg_right h2 (hpos s hs).le
    have h7 := mul_le_mul_of_nonneg_left h3 h4
    linarith
  refine (LipschitzWith.of_le_add fun x y => ?_).continuous
  rw [Real.dist_eq]
  rcases le_total (max x t₂) (max y t₂) with h | h
  · exact (hmono _ _ (le_max_right _ _) h).trans (le_add_of_nonneg_right (abs_nonneg _))
  · refine (key _ _ (le_max_right _ _) h).trans (add_le_add_right ?_ _)
    exact (le_abs_self _).trans (abs_max_sub_max_le_abs x y t₂)

/-- **The units of all diagrams**, with common constants, and the cost bounds in these units. -/
theorem film_units (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v}) (hc : UniformCosts.{v})
    (hl : UniformSupportLines.{v}) : ∃ (κ : Const) (C : ℝ) (ν : ℕ), 1 ≤ C ∧ 1 ≤ ν ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), ∃ U : Units κ,
        U.α = X.α ∧ U.d = X.d ∧ U.v = rawSpeed X ∧ (∀ s, κ.t₀ ≤ s → IsScale X s (U.A s)) ∧
          CostsOn U (X.law.prod X.law) (film X) C ν := by
  obtain ⟨_,_,s₀,-,-,-,hsc⟩ := hs
  obtain ⟨rS,-,slow⟩ := Interior.slow_scale hr
  obtain ⟨a,b,R,t₃,ha,-,hb,hR,-,hrat⟩ := hr
  obtain ⟨B₀,C₁,t₁,m,hB₀,hC₁,ht₁,-,hlin⟩ := hl
  obtain ⟨t₀,ht₀,hcost⟩ := hc
  obtain ⟨ν,r₀,hν,hr₀,hcost⟩ := hcost (1/8) (by norm_num) (by norm_num)
  let rs := max r₀ (max t₁ (max rS (max t₃ s₀)))
  have a1 : r₀ ≤ rs := le_max_left _ _
  have a2 : t₁ ≤ rs := (le_max_left _ _).trans (le_max_right _ _)
  have a3 : rS ≤ rs := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have a4 : t₃ ≤ rs := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have a5 : s₀ ≤ rs := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨C₂,hC₂,hcost⟩ := hcost rs a1
  have hB : 0 < B₀ := by linarith
  obtain ⟨t₂,ht₂,slow⟩ := slow rs a3 B₀ hB
  have ht₂' : 1 ≤ t₂ := ht₀.trans (hr₀.trans (a1.trans ht₂))
  have hrs : 0 < rs := by linarith
  have hR₂ : R ≤ 2*R^2 := by nlinarith
  let κ : Const := {
    t₀ := t₂, a := min a (1-2*b), R := 2*R^2, C := C₁, V := 96*Real.exp 1, m := m
    t₀_ge := ht₂', a_pos := lt_min ha (by linarith), R_ge := hR.trans hR₂, C_ge := hC₁
    V_ge := by positivity }
  refine ⟨κ,C₂+1,ν,by linarith,hν,fun S _ X => ?_⟩
  obtain ⟨⟨A₀,hA₀⟩,hX⟩ := hcost S X
  obtain ⟨-,⟨lam,hlam⟩,hev⟩ := hX A₀ hA₀
  have big {s : ℝ} (h : t₂ ≤ s) : t₀ ≤ s := (hr₀.trans (a1.trans ht₂)).trans h
  have hrsA := hA₀ rs (hr₀.trans a1)
  set Q := A₀ rs^2/rs
  have hA₁ : 0 < A₀ rs := zero_lt_one.trans_le hrsA.1
  have hQ : 0 < Q := div_pos (pow_pos hA₁ 2) hrs
  obtain ⟨⟨hlam₀,-⟩,h2,h3,-,h5,h6,h7,-,h9⟩ := hlin S X rs (A₀ rs) lam a2 hrsA hlam
  have hpos (s) (h : t₂ ≤ s) : 0 < A₀ s := zero_lt_one.trans_le (hA₀ s (big h)).1
  have hmono (s t) (h : t₀ ≤ s) (hst : s ≤ t) : A₀ s ≤ A₀ t :=
    Interior.scale_grows (by linarith) hst (hA₀ s h) (hA₀ t (h.trans hst))
  have hr' (s t) (h : t₂ ≤ s) (hst : s ≤ t) := hrat S X s t (A₀ s) (A₀ t)
    (a4.trans (ht₂.trans h)) hst (hA₀ s (big h)) (hA₀ t (big (h.trans hst)))
  have hslow {t : ℝ} (h : t₂ ≤ t) : B₀*(A₀ t^2/t) < Q := slow S X t (A₀ t) (A₀ rs) h
    (hA₀ t (big h)) hrsA
  have near {h x : ℝ} (hh : 0 < h) (hx : |x| ≤ Q*h) :
      h*phi X.speed (x/h) = costShape X lam h x := (h2 h x hh hx).2.symm
  let q := Q/(2*B₀)
  have hq : 0 < q := by positivity
  have hqQ : 2*q ≤ Q := by
    simp only [q]
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    nlinarith
  have hA {t : ℝ} (h : t₂ ≤ t) : A₀ (max t t₂) = A₀ t := by rw [max_eq_left h]
  let U : Units κ := {
    α := X.α, d := X.d, v := rawSpeed X, q := q
    A := fun s => A₀ (max s t₂), Φ := fun h x => costShape X lam h (-x)
    α_pos := X.pos, α_le := X.α.2.2, d_pos := Real.sqrt_pos.2 X.pos
    d_le := Real.sqrt_le_one.2 X.α.2.2
    q_pos := hq
    v_abs := speed_abs X
    one_le := fun t => (hA₀ _ (big (le_max_right _ _))).1
    mono := fun s t h => hmono _ _ (big (le_max_right _ _)) (max_le_max_right _ h)
    ratios := by
      intro s t h hst
      change t₂ ≤ s at h
      rw [hA h,hA (h.trans hst)]
      obtain ⟨g1,-,g2⟩ := hr' s t h hst
      refine ⟨le_trans ?_ g1,g2⟩
      have hy : 1 ≤ t/s := (one_le_div (by linarith)).2 hst
      exact div_le_div₀ (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_le_rpow_of_exponent_le hy (min_le_left _ _)) (by linarith) hR₂
    cone := by
      intro t h
      change t₂ ≤ t at h
      rw [hA h]
      refine velocity_power (by linarith) h (min_le_right _ _) (hpos t₂ le_rfl)
        (hpos t h).le (hr' t₂ t le_rfl h).2.1 ?_
      have := hslow le_rfl
      simp only [q]
      rw [mul_div_assoc',le_div_iff₀ (by positivity)]
      linarith
    nonneg := fun h x hh => h5 h (-x) hh
    decreasing := fun h t x hh hht => h6 h t (-x) hh hht
    linear := by
      intro t h x hx
      change t₂ ≤ t at h
      rw [hA h] at hx ⊢
      rw [div_le_iff₀' (by linarith : (0:ℝ) < C₁)]
      have := (h9 t (A₀ t) (a2.trans (ht₂.trans h)) (hA₀ t (big h)) (hslow h) (-x)).1
      rw [abs_neg] at this
      exact this hx
    polynomial := by
      intro t h x hx
      change t₂ ≤ t at h
      rw [hA h]
      have ht : 0 < t := by linarith
      have hx' : |-x| ≤ q*t := by rwa [abs_neg]
      have := (h9 t (A₀ t) (a2.trans (ht₂.trans h)) (hA₀ t (big h)) (hslow h) (-x)).2 (by
        have h1 : |-x|/t ≤ q := (div_le_iff₀ ht).2 hx'
        have h2 := mul_le_mul_of_nonneg_left h1 hB.le
        have h3 : B₀*q = Q/2 := by simp only [q]; field_simp
        linarith)
      rw [near ht (hx'.trans (mul_le_mul_of_nonneg_right (by linarith) ht.le)),abs_neg] at this
      exact this }
  have F : Fitting U X A₀ t₀ Q lam := {
    steady := {
      scale := scale_steady ht₂' (fun s t h => hmono s t (big h))
        (fun s h => ((hsc S X s (a5.trans (ht₂.trans h))).2 _ (hA₀ s (big h))).2) hpos
        (fun s t h hst => (hr' s t h hst).2.2)
      shape := by
        intro x h hh
        have hk := Interior.kappa_nn X lam
        have hL : LipschitzOnWith ⟨kappa X.speed lam,hk⟩ (fun h => costShape X lam h (-x))
            (Ici 0) := LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
          have := h7 s t (-x) (-x) hs ht
          rw [sub_self,abs_zero,mul_zero,add_zero] at this
          exact this
        exact hL.continuousOn.continuousAt (Ici_mem_nhds hh) }
    α_eq := rfl, d_eq := rfl, v_eq := rfl
    t₀_le := big le_rfl
    scale := fun s => rfl
    mono := hmono
    cone := hqQ
    cut := by
      intro h x hh
      change _ = costShape X lam h (- -x)
      rw [neg_neg]
      unfold cutDual
      split_ifs with hx
      · refine near hh ?_
        rwa [abs_div,abs_of_pos hh,div_le_iff₀ hh] at hx
      · rw [Interior.shape_scaled hh,h3 _ (not_le.1 hx).le]
        rfl
    inside := by
      intro h x hh hx
      change _ = costShape X lam h (- -x)
      rw [neg_neg]
      exact near hh hx }
  refine ⟨U,rfl,rfl,rfl,fun s h => ?_,film_costs F (by linarith) fun T u z hT hu => ?_⟩
  · change IsScale X s (A₀ (max s t₂))
    rw [hA h]
    exact hA₀ s (big h)
  · obtain ⟨G,mG,h⟩ := hev lam hlam 0 T u z le_rfl hT hu
    exact ⟨G,mG,h⟩

end TetrominoDeposition.Mix.Strip
