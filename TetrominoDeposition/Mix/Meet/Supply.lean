/-
Le Chen. Proof of L:mix-meet, closing: the union over the pieces and the
two extremes, the choice of the exponents, and `MeetSupply`. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Meet.Panels
public import TetrominoDeposition.Mix.Meet.Ordinary
import TetrominoDeposition.Shells.Selected.ClusterScheme
import TetrominoDeposition.Shells.Selected.ClusterDecay
import TetrominoDeposition.Shells.Selected.ClusterControl
import TetrominoDeposition.Shells.Selected.ClusterPiece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Meet

open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Diameter
open Shells.Selected
open Interior (FilmData film_data)

universe v

lemma DearPiece.mono {v T a l b d d' : ℝ} {m : ℕ} {site : Fin m → ℤ} {offer : Fin m → ℝ}
    {X : AxisZ} (hd : d ≤ d') (h : DearPiece v T a l b d' site offer X) :
    DearPiece v T a l b d site offer X :=
  let ⟨p, hp, hc⟩ := h
  ⟨p, hp, hd.trans_lt hc⟩

/-- The union over the N pieces: the cost on each, the width once, the two extremes on each. -/
lemma union {Ω : Type*} [MeasurableSpace Ω] (D : Data Ω) {T r h w W b d u x z : ℝ} {n m N : ℕ}
    {site : Fin m → ℤ} {offer : Fin m → ℝ} (hb : 0 ≤ b) (hn : 0 < n) (hr : 0 < r)
    (hN : N*(n*r) = T) (hh : 4*(n*r) ≤ h) (hw : w ≤ W)
    (hcost : ∀ j < N, D.law.real {ω | DearPiece D.v T (j*(n*r)) (n*r) b d site offer
      (D.read ω)} ≤ u)
    (hwide : D.law.real {ω | Wide 0 T b w (.free site) offer (D.read ω)} ≤ x)
    (hmiss : ∀ j < N, ∀ right,
      D.law.real {ω | Miss D.v T (j*(n*r)) r n W d site offer right (D.read ω)} ≤ z) :
    D.law.real {ω | ¬ MeetsOften T h b site offer (D.read ω)} ≤ N*u + x + 2*N*z := by
  have := D.prob
  let V := fun j : ℕ => {ω | DearPiece D.v T (j*(n*r)) (n*r) b d site offer (D.read ω)}
  let E := fun j : ℕ => fun right =>
    {ω | Miss D.v T (j*(n*r)) r n W d site offer right (D.read ω)}
  let A := {ω | Wide 0 T b w (.free site) offer (D.read ω)}
  let U := fun j => V j ∪ (E j true ∪ E j false)
  have hU : ∀ j ∈ Finset.range N, D.law.real (U j) ≤ u + 2*z := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    rw [two_mul]
    exact (measureReal_union_le _ _).trans (add_le_add (hcost j hj)
      ((measureReal_union_le _ _).trans (add_le_add (hmiss j hj true) (hmiss j hj false))))
  have hv : D.law.real (⋃ j ∈ Finset.range N, U j) ≤ N*u + 2*N*z := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hU).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  refine le_trans (b := D.law.real (A ∪ ⋃ j ∈ Finset.range N, U j)) ?_
    ((measureReal_union_le _ _).trans ((add_le_add hwide hv).trans_eq (by ring)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [D.support] with ω hω hbad
  by_contra hout
  have hout := not_or.mp (show ¬ (ω ∈ A ∨ ω ∈ ⋃ j ∈ Finset.range N, U j) from hout)
  have hoff : ∀ j < N, ω ∉ U j := fun j hj h =>
    hout.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, h⟩)
  refine hbad (meets (D.cut _ hω.1) hb hn hr hN hh hw
    (fun j hj h => hoff j hj (.inl h)) hout.1 fun j hj right hm => hoff j hj (.inr ?_))
  cases right
  · exact .inr hm
  · exact .inl hm

/-- The least cost of a miss pays for a contender: T^(θ/4) A_l ≤ c n A_r for l = n r. -/
lemma pay {T θ c Ar Al : ℝ} {n : ℕ} (hT : 0 < T) (hc : 0 < c) (hA : 0 < Ar)
    (hb : T^(θ/2) ≤ c^2*n) (hr : Al / Ar ≤ Real.sqrt n) : T^(θ/4) * Al ≤ c*n*Ar := by
  have h1 : T^(θ/4) ≤ c * Real.sqrt n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← Real.rpow_natCast, ← Real.rpow_mul hT.le]
    convert hb using 2
    push_cast
    ring
  have h2 : Al ≤ Real.sqrt n * Ar := (div_le_iff₀ hA).mp hr
  calc _ ≤ T^(θ/4) * (Real.sqrt n * Ar) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ c * Real.sqrt n * (Real.sqrt n * Ar) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = c * (Real.sqrt n * Real.sqrt n) * Ar := by ring
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- **L:mix-meet.** -/
theorem meet_supply : MeetSupply.{v} := by
  intro hs hratio ho hdiam hloss p κ hp hκ
  obtain ⟨c, d, r₀, hc, hd, -, hmiss⟩ := panel_miss hloss
  obtain ⟨δ, C₂, T₂, hδ, hC₂, -, hdiam⟩ := hdiam p 1 κ hp le_rfl hκ
  obtain ⟨_, _, s₀, -, -, -, hs'⟩ := id hs
  obtain ⟨_, _, _, t₀, -, -, -, -, -, hratio⟩ := hratio
  let θ := min κ δ / 4
  have hθ : 0 < θ := div_pos (lt_min hκ.1 hδ) (by norm_num)
  have hk : 2*θ < κ := by
    unfold θ
    linarith only [hκ.1, min_le_left κ δ]
  have he : 2*θ < δ := by
    unfold θ
    linarith only [hδ, min_le_right κ δ]
  obtain ⟨C₁, T₁, hC₁, -, hdear⟩ := dear_low hs ho hp hκ (show 0 < θ/4 by positivity)
  have ht := tendsto_rpow_atTop (show 0 < 1-κ by linarith only [hκ.2])
  obtain ⟨T₃, hT₃⟩ := ((Cluster.scheme hθ hk he hc hd).and
    (ht.eventually_ge_atTop (max r₀ (max s₀ t₀)))).exists_forall_of_atTop
  refine ⟨θ, θ/2, C₁+C₂+80, max (max 1 T₁) (max T₂ T₃), hθ, half_pos hθ, by linarith,
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro S _ X T As hT hAs m hm site hsite offer
  obtain ⟨⟨hT1, hT₁⟩, hT₂, hT₃'⟩ := (max_le_iff.1 hT).imp max_le_iff.1 max_le_iff.1
  obtain ⟨⟨N, n, r, h⟩, hbig⟩ := hT₃ T hT₃'
  obtain ⟨hr₀, hbig⟩ := max_le_iff.1 hbig
  obtain ⟨hs₀, ht₀⟩ := max_le_iff.1 hbig
  obtain ⟨D⟩ := film_data X
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have hα : 0 < X.α := X.pos
  have hXd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.panels
  have hrl : r ≤ n*r := le_mul_of_one_le_left h.pos.le hn
  have hl := h.duration.trans hrl
  have hl0 : 0 < n*r := h.pos.trans_le hrl
  have hend : ∀ j < N, (j:ℝ)*(n*r) + n*r ≤ T := fun j hj => Cluster.piece_end hl0 h.fill hj
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · have := h.fill
      rw [h0, Nat.cast_zero, zero_mul] at this
      exact absurd this hT0.ne
    · exact h0
  have hrT : r ≤ T := by
    have := hend 0 hN0
    rw [Nat.cast_zero, zero_mul, zero_add] at this
    exact hrl.trans this
  obtain ⟨Ar, hAr, -⟩ := (hs' S X r (hs₀.trans h.duration)).1
  obtain ⟨Al, hAl, -⟩ := (hs' S X (n*r) (hs₀.trans hl)).1
  obtain ⟨A, hA, -⟩ := (hs' S X T ((hs₀.trans h.duration).trans hrT)).1
  have hAr0 : 0 < Ar := zero_lt_one.trans_le hAr.1
  have hA0 : 0 < A := zero_lt_one.trans_le hA.1
  have hpay : T^(θ/4) * (Al / X.d) ≤ c*n*(Ar / X.d) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (pay hT0 hc hAr0 h.budget ?_) hXd.le
    have := (hratio S X r (n*r) Ar Al (ht₀.trans h.duration) hrl hAr hAl).2.2
    rwa [mul_div_cancel_right₀ _ h.pos.ne'] at this
  have hwidth : T^(-δ) * A^2 ≤ d * Ar^2 := by
    have h1 := (hratio S X r T Ar A (ht₀.trans h.duration) hrT hAr hA).2.2
    have h2 : (A / Ar)^2 ≤ T / r :=
      (Real.le_sqrt (by positivity) (div_nonneg hT0.le h.pos.le)).mp h1
    have h3 := (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hT0.le (-δ))).trans h.width
    rwa [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h3
  have hμ : D.data.μ = filmLaw X := by
    change D.data.law.map D.data.read = _
    rw [D.law, D.read]
    rfl
  have hcost : ∀ j < N, D.data.law.real {ω | DearPiece D.data.v (T / X.α)
      (j*(n*(r / X.α))) (n*(r / X.α)) (As / X.d) (c*n*(Ar / X.d)) site offer
        (D.data.read ω)} ≤ C₁ * T^(-1:ℝ) := by
    intro j hj
    have h1 := hdear S X D T As (n*r) Al hT₁ hAs hl hAl (j*(n*r)) (by positivity) (hend j hj)
      m site offer hsite
    rw [D.law, D.read, D.speed]
    have := X.prob
    refine (measureReal_mono fun ω hω => ?_).trans h1
    have h2 := DearPiece.mono hpay hω
    rwa [show (j:ℝ)*(n*(r / X.α)) = j*(n*r) / X.α by ring,
      show (n:ℝ)*(r / X.α) = n*r / X.α by ring] at h2
  have hwide := (hdiam S X T A As 0 hT₂ hA hAs m (.free site) hsite).2
  rw [← hμ] at hwide
  have key := union D.data (h := T^(1-θ) / X.α) (N := N) (z := Real.exp (-c*n))
    (div_nonneg (zero_le_one.trans hAs.1) hXd.le) h.panels (div_pos h.pos hα)
    (by rw [← h.fill]; ring)
    (by rw [show 4*((n:ℝ)*(r / X.α)) = 4*(n*r) / X.α by ring]
        exact div_le_div_of_nonneg_right h.fit hα.le)
    hwidth hcost (Cluster.narrow D.data hwide offer) (fun j hj right =>
      hmiss S X D.data ⟨D.law, D.read, D.speed⟩ r Ar (hr₀.trans h.duration) hAr n h.panels
        (T / X.α) (j*(n*(r / X.α))) (div_pos hT0 hα)
        (mul_nonneg (Nat.cast_nonneg j) (mul_nonneg (Nat.cast_nonneg n) (div_pos h.pos hα).le))
        (by rw [show (j:ℝ)*(n*(r / X.α)) + n*(r / X.α) = (j*(n*r) + n*r) / X.α by ring]
            exact div_le_div_of_nonneg_right (hend j hj) hα.le)
        m hm site offer right)
  rw [D.law, D.read] at key
  refine key.trans ?_
  have hNT : (N:ℝ) ≤ T^κ := by
    have h1 := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) N)).trans_eq h.fill
    rw [Real.rpow_sub hT0, Real.rpow_one, ← mul_div_assoc,
      div_le_iff₀ (Real.rpow_pos_of_pos hT0 _), mul_comm] at h1
    exact le_of_mul_le_mul_left h1 hT0
  have e1 : (N:ℝ) * (C₁ * T^(-1:ℝ)) ≤ C₁ * T^(-(θ/2)) := by
    have h1 : (N:ℝ) * T^(-1:ℝ) ≤ T^(-(θ/2)) := by
      refine (mul_le_mul_of_nonneg_right hNT (Real.rpow_nonneg hT0.le _)).trans ?_
      rw [← Real.rpow_add hT0]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hκ.2, hk, hθ])
    calc _ = C₁ * ((N:ℝ) * T^(-1:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
  have e2 : C₂ * T^(-δ) ≤ C₂ * T^(-(θ/2)) := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [he, hθ])) (by linarith)
  have e3 := h.decay hT0 hc
  linarith only [e1, e2, e3]

end TetrominoDeposition.Mix.Meet
