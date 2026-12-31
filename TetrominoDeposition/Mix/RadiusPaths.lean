/-
Le Chen. L:mix-shell-path. One path in a window of time around zero at the scale A of the
radius r, with one site within K A²: its cost from below, and under a cap of its cost the
range, the cost of every piece and the motion over short times. All in sticky units. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NestedLines
public import TetrominoDeposition.Mix.NestedSplit
public import TetrominoDeposition.Shells.Variables.Extrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Radii

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Variables Nested

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {Y : AxisZ} {o : ZeroOption} {p : History}
  {d e : Layer} {A qs lam ε M f γ W r v N B₀ C t₁ K B H h η q : ℝ} {k m : ℕ}

/-- One field at the scale A of the radius r, with the bounds of L:mix-nesting. -/
structure Near (X : Diagram S) (Y : AxisZ) (A qs lam ε M f γ W r v N B₀ C t₁ : ℝ) (m k : ℕ) :
    Prop where
  bound : NestedBound X A qs lam ε M f γ W r r v N k Y
  shape : ShapeOk X lam qs B₀ C t₁ m
  cut : Cutting Y
  eps : 0 < ε
  eps_le : ε ≤ 1 / 4
  M : 1 ≤ M
  f : 0 < f
  γ : 0 < γ
  W : 1 ≤ W
  v : 1 ≤ v
  A : 1 ≤ A
  r : 1 ≤ r
  C : 1 ≤ C

/-- D_K, the coefficient of the lower bound. -/
def lowCost (M v : ℝ) (k : ℕ) (K : ℝ) : ℝ := M * (v + Real.log (2 + M * (1 + K))) ^ k

/-- H, the range under the cap B. -/
def range (M f γ W v : ℝ) (k : ℕ) (K B : ℝ) : ℝ := M * (1 + K) + (B + M * v ^ k * W ^ γ) / f

/-- The bound for the cost of a piece. -/
def pieceCost (M f γ W v : ℝ) (k : ℕ) (K B : ℝ) : ℝ :=
  B + 3 * lowCost M v k (range M f γ W v k K B) * W ^ γ

namespace Near

section
variable (g : Near X Y A qs lam ε M f γ W r v N B₀ C t₁ m k)
include g

lemma lowCost_nonneg (hK : 0 ≤ K) : 0 ≤ lowCost M v k K := by
  have h₁ := g.M; have h₂ := g.v
  have h₃ : 0 ≤ Real.log (2 + M * (1 + K)) := Real.log_nonneg (by nlinarith)
  unfold lowCost; positivity

lemma range_ge (hK : 0 ≤ K) (hB : 0 ≤ B) : K ≤ range M f γ W v k K B := by
  have h₁ := g.M; have h₂ := g.v; have h₃ := g.f; have h₄ := g.W
  have h₅ : 0 ≤ (B + M * v ^ k * W ^ γ) / f := by positivity
  unfold range; nlinarith

lemma toll (h : ageBetween X d e ≤ W * r) : (max (ageBetween X d e) 1 / r) ^ γ ≤ W ^ γ := by
  have h₁ := g.r; have h₂ := g.W
  refine Real.rpow_le_rpow (by positivity) ?_ g.γ.le
  rw [div_le_iff₀ (by linarith)]
  exact max_le h (one_le_mul_of_one_le_of_one_le h₂ h₁)

/-- **The lower bound.** -/
lemma low (hK : 0 ≤ K) (hp : p.Valid Y o) (hw : InWindow X W r r p.first p.last)
    (hd : p.On o d) (hs : |(p.site d:ℝ)| ≤ K * A ^ 2) :
    -(lowCost M v k K * A * (max (ageBetween X p.first p.last) 1 / r) ^ γ) ≤ historyCost X p := by
  have hM := g.M; have hv := g.v; have hr := g.r; have hf := g.f
  have hA : 0 < A := by linarith [g.A]
  have hA2 : 0 < A ^ 2 := by positivity
  let θ := (max (ageBetween X p.first p.last) 1 / r) ^ γ
  have hθ : 0 ≤ θ := by positivity
  have hρ : 1 ≤ M * (1 + K) := one_le_mul_of_one_le_of_one_le hM (by linarith)
  have hl : 0 ≤ Real.log (2 + M * (1 + K)) := Real.log_nonneg (by linarith)
  by_cases hall : ∀ e, p.On o e → 1 + |(p.site e:ℝ)| / A ^ 2 ≤ M * (1 + K)
  · have h1 := g.bound.lower o p hp hw _ hρ fun e he => by
      change |(p.site e:ℝ)| ≤ _
      rw [← div_le_iff₀ hA2]; linarith [hall e he]
    have h2 : 0 ≤ (1 - ε) * costShape X lam (ageBetween X p.first p.last)
        ((p.finish:ℝ) - p.start) :=
      mul_nonneg (by linarith [g.eps_le]) (g.shape.nonneg _ _ (age_nonneg hp.2.2.1))
    have h3 : lowCost M v k K * A * θ = M * A * (v + Real.log (2 + M * (1 + K))) ^ k * θ := by
      unfold lowCost; ring
    change -(lowCost M v k K * A * θ) ≤ _
    rw [h3]
    simp only [θ] at *
    linarith
  · push Not at hall
    obtain ⟨e, he, hlt⟩ := hall
    have h0 : 1 + |(p.site d:ℝ)| / A ^ 2 ≤ 1 + K := by
      have := (div_le_iff₀ hA2).2 hs
      linarith
    have h1 := g.bound.far o p hp hw d e hd he
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h0 (by linarith)) hlt)
    have h2 : 0 ≤ f * (1 + |(p.site e:ℝ)| / A ^ 2) := by positivity
    have h3 : v ^ k ≤ (v + Real.log (2 + M * (1 + K))) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have h4 : M * v ^ k * θ ≤ lowCost M v k K * θ := by unfold lowCost; gcongr
    have h5 : -(lowCost M v k K * θ) ≤ historyCost X p / A := by
      simp only [θ] at *
      linarith
    rw [le_div_iff₀ hA] at h5
    calc _ = -(lowCost M v k K * θ) * A := by simp only [θ]; ring
      _ ≤ _ := h5

/-- The same with the largest time factor. -/
lemma low_all (hK : 0 ≤ K) (hp : p.Valid Y o) (hw : InWindow X W r r p.first p.last)
    (hd : p.On o d) (hs : |(p.site d:ℝ)| ≤ K * A ^ 2) :
    -(lowCost M v k K * W ^ γ * A) ≤ historyCost X p := by
  have hA := g.A
  have h0 := g.lowCost_nonneg hK
  refine le_trans (neg_le_neg ?_) (g.low hK hp hw hd hs)
  calc _ ≤ lowCost M v k K * A * W ^ γ :=
        mul_le_mul_of_nonneg_left (g.toll hw.2.2) (by positivity)
    _ = _ := by ring

/-- **The range** under a cap of the cost. -/
lemma sites (hK : 0 ≤ K) (hB : 0 ≤ B) (hp : p.Valid Y o)
    (hw : InWindow X W r r p.first p.last) (hd : p.On o d) (hs : |(p.site d:ℝ)| ≤ K * A ^ 2)
    (hc : historyCost X p ≤ B * A) (he : p.On o e) :
    |(p.site e:ℝ)| ≤ range M f γ W v k K B * A ^ 2 := by
  have hM := g.M; have hv := g.v; have hf := g.f; have hW := g.W
  have hA : 0 < A := by linarith [g.A]
  have hA2 : 0 < A ^ 2 := by positivity
  rw [← div_le_iff₀ hA2]
  have hrest : 0 ≤ (B + M * v ^ k * W ^ γ) / f := by positivity
  rcases le_or_gt (1 + |(p.site e:ℝ)| / A ^ 2) (M * (1 + K)) with h | h
  · unfold range; linarith
  have h0 : 1 + |(p.site d:ℝ)| / A ^ 2 ≤ 1 + K := by
    have := (div_le_iff₀ hA2).2 hs
    linarith
  have h1 := g.bound.far o p hp hw d e hd he
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h0 (by linarith)) h)
  have h2 : historyCost X p / A ≤ B := (div_le_iff₀ hA).2 hc
  have h3 : M * v ^ k * (max (ageBetween X p.first p.last) 1 / r) ^ γ ≤ M * v ^ k * W ^ γ :=
    mul_le_mul_of_nonneg_left (g.toll hw.2.2) (by positivity)
  have h4 : 1 + |(p.site e:ℝ)| / A ^ 2 ≤ (B + M * v ^ k * W ^ γ) / f := by
    rw [le_div_iff₀' hf]; linarith
  have h5 : 0 ≤ M * (1 + K) := by positivity
  unfold range; linarith

/-- **The cost of every piece.** -/
lemma piece (hK : 0 ≤ K) (hB : 0 ≤ B) (hp : p.Valid Y o)
    (hw : InWindow X W r r p.first p.last) {c : Layer} (hc : p.On o c)
    (hs : |(p.site c:ℝ)| ≤ K * A ^ 2) (hcost : historyCost X p ≤ B * A) (hd : p.On o d)
    (he : p.On o e) (hde : d ≤ e) :
    |historyCost X (p.restrict d e)| ≤ pieceCost M f γ W v k K B * A := by
  have hsite := fun e he => g.sites (e := e) hK hB hp hw hc hs hcost he
  have hH := hK.trans (g.range_ge hK hB)
  have hf := on_first hp
  have hl := on_last hp
  have part : ∀ a b, p.On o a → p.On o b → a ≤ b →
      -(lowCost M v k (range M f γ W v k K B) * W ^ γ * A) ≤ historyCost X (p.restrict a b) :=
    fun a b ha hb hab => by
      refine g.low_all hH (cut_valid g.cut hp ha hb hab) (window_sub hw ha.2.1 hb.2.2)
        (d := a) ⟨ha.1, le_rfl, hab⟩ ?_
      rw [cut_site g.cut hp ha hb ⟨le_rfl, hab⟩]
      exact hsite a ha
  have h₁ := part _ d hf hd hd.2.1
  have h₂ := part d e hd he hde
  have h₃ := part e _ he hl he.2.2
  have h₄ := cost_parts (X := X) g.cut hp hf hd he hl hd.2.1 hde he.2.2
  have h₅ : historyCost X (p.restrict p.first p.last) ≤ B * A := by
    refine le_trans (le_of_eq ?_) hcost
    rw [raw_cost, raw_cost, full_cut hp]
  have hA := g.A
  have h₆ := mul_nonneg hB (show 0 ≤ A by linarith)
  have h₇ : 0 ≤ lowCost M v k (range M f γ W v k K B) * W ^ γ * A := by
    have := g.lowCost_nonneg hH
    have := g.W
    positivity
  have e : pieceCost M f γ W v k K B * A =
      B * A + 3 * (lowCost M v k (range M f γ W v k K B) * W ^ γ * A) := by
    unfold pieceCost; ring
  rw [e, abs_le]
  constructor <;> linarith

/-- **The motion** over times up to h, whose scale A' is at most q A. -/
lemma motion (hK : 0 ≤ K) (hB : 0 ≤ B) (hp : p.Valid Y o)
    (hw : InWindow X W r r p.first p.last) {c : Layer} (hc : p.On o c)
    (hs : |(p.site c:ℝ)| ≤ K * A ^ 2) (hcost : historyCost X p ≤ B * A) (hd : p.On o d)
    (he : p.On o e) (hde : d ≤ e) {A' : ℝ} (hh : t₁ ≤ h) (hA' : IsScale X h A')
    (hwidth : B₀ * (A' ^ 2 / h) < qs) (hle : ageBetween X d e ≤ h) (hq : A' ≤ q * A)
    (hη : q ^ 2 ≤ η) (hη' : C * (4 * pieceCost M f γ W v k K B) * q ≤ η) :
    |(p.site e:ℝ) - p.site d| ≤ η * A ^ 2 := by
  have hA : 0 < A := by linarith [g.A]
  have hA0 : 0 < A' := by linarith [hA'.1]
  have hC := g.C; have hM := g.M; have hv := g.v; have hW := g.W
  let R := range M f γ W v k K B
  have hR : 0 ≤ R := hK.trans (g.range_ge hK hB)
  have hsite := fun e he => g.sites (e := e) hK hB hp hw hc hs hcost he
  have hpiece := (abs_le.1 (g.piece hK hB hp hw hc hs hcost hd he hde)).2
  have hlR := g.lowCost_nonneg hR
  have hWγ : 1 ≤ W ^ γ := Real.one_le_rpow hW g.γ.le
  let z := (p.site e:ℝ) - p.site d
  by_contra hn
  have hz : η * A ^ 2 < |z| := not_le.1 hn
  have hbig : A' ^ 2 ≤ |z| := by
    calc A' ^ 2 ≤ (q * A) ^ 2 := pow_le_pow_left₀ hA0.le hq 2
      _ = q ^ 2 * A ^ 2 := by ring
      _ ≤ η * A ^ 2 := by gcongr
      _ ≤ |z| := hz.le
  have hlow := g.bound.lower o (p.restrict d e) (cut_valid g.cut hp hd he hde)
    (window_sub hw hd.2.1 he.2.2) (1 + R) (by linarith) fun c hc => by
      change |((p.restrict d e).site c:ℝ)| ≤ _
      rw [cut_site g.cut hp hd he hc.2, add_sub_cancel_left]
      exact hsite c ⟨hc.1, hd.2.1.trans hc.2.1, hc.2.2.trans he.2.2⟩
  have ef : (p.restrict d e).finish = p.site e := cut_site g.cut hp hd he ⟨hde, le_rfl⟩
  rw [ef] at hlow
  change (1 - ε) * costShape X lam (ageBetween X d e) z -
    M * A * (v + Real.log (2 + (1 + R))) ^ k * (max (ageBetween X d e) 1 / r) ^ γ ≤ _ at hlow
  have hl0 : 0 ≤ Real.log (2 + (1 + R)) := Real.log_nonneg (by linarith)
  have hpen : M * A * (v + Real.log (2 + (1 + R))) ^ k *
      (max (ageBetween X d e) 1 / r) ^ γ ≤ lowCost M v k R * W ^ γ * A := by
    have h1 : Real.log (2 + (1 + R)) ≤ Real.log (2 + M * (1 + R)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    have h2 := g.toll (window_sub hw hd.2.1 he.2.2).2.2
    have h3 : 0 ≤ (max (ageBetween X d e) 1 / r) ^ γ := by have := g.r; positivity
    have h4 : 0 ≤ Real.log (2 + M * (1 + R)) := hl0.trans h1
    calc _ ≤ M * A * (v + Real.log (2 + M * (1 + R))) ^ k * W ^ γ :=
          mul_le_mul (by gcongr) h2 h3 (by positivity)
      _ = _ := by unfold lowCost; ring
  have hΦ0 := g.shape.nonneg (ageBetween X d e) z (age_nonneg hde)
  have hanti := g.shape.anti _ _ z (age_nonneg hde) hle
  have hpc : lowCost M v k R * W ^ γ ≤ pieceCost M f γ W v k K B := by
    have : 0 ≤ lowCost M v k R * W ^ γ := by positivity
    unfold pieceCost; simp only [R] at *; linarith
  have hpc' := mul_le_mul_of_nonneg_right hpc hA.le
  have hΦ : costShape X lam h z ≤ 4 * pieceCost M f γ W v k K B * A := by
    have h1 : 1 / 2 * costShape X lam (ageBetween X d e) z ≤
        (1 - ε) * costShape X lam (ageBetween X d e) z :=
      mul_le_mul_of_nonneg_right (by linarith [g.eps_le]) hΦ0
    linarith
  have hlo := g.shape.low h A' z hh hA' hwidth hbig
  have hP : 0 ≤ pieceCost M f γ W v k K B := le_trans (by positivity) hpc
  have h1 : |z| ≤ C * (4 * pieceCost M f γ W v k K B) * q * A ^ 2 := by
    calc |z| = A' * (|z| / A' ^ 2) * A' := by field_simp
      _ ≤ C * (4 * pieceCost M f γ W v k K B * A) * A' :=
        mul_le_mul_of_nonneg_right (hlo.trans (mul_le_mul_of_nonneg_left hΦ (by linarith))) hA0.le
      _ ≤ C * (4 * pieceCost M f γ W v k K B * A) * (q * A) := by gcongr
      _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_right hη' (sq_nonneg A)
  linarith

end

end Near

end TetrominoDeposition.Mix.Radii
