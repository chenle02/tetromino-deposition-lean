/-
Le Chen. **L:mix-nesting, the far-site bound of E:mix-59.** The path is cut at the given visit
and at its farthest site. The lower bound holds on the three pieces, and the middle one moves
most of the way to the farthest site, which costs a multiple of the distance over the scale. A
small part of it pays for the logarithm of the distance. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.NestedLower
import TetrominoDeposition.Shells.CuttingPlanarity.Closure
import TetrominoDeposition.Shells.Variables.Slice
import Mathlib.Tactic.FieldSimp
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
open Shells (History Layer ZeroOption RegularAxis IsLayer time Cutting)
open Shells.Variables (Band Box span cut_endpoints cut_box cost_three on_first on_last farthest
  time_mono)

universe v
variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {A : ℝ → ℝ}
  {t₀ a K qs lam ε C G κ γ W Z r T ρ B c R M M₀ : ℝ} {k : ℕ} {Y : AxisZ}

/-- The first line of E:mix-59 as a property of one field. -/
def LowerLine (X : Diagram S) (B lam ε M γ W T r v : ℝ) (k : ℕ) (Y : AxisZ) : Prop :=
  ∀ (o : ZeroOption) (p : History), p.Valid Y o → InWindow X W T r p.first p.last →
    ∀ ρ : ℝ, 1 ≤ ρ → p.Confined o {i | |(i:ℝ)| ≤ (ρ - 1) * B ^ 2} →
      let h := ageBetween X p.first p.last
      (1 - ε) * costShape X lam h ((p.finish:ℝ) - p.start) -
        M * B * (v + Real.log (2 + ρ)) ^ k * (max h 1 / T) ^ γ ≤ historyCost X p

/-- The second line of E:mix-59 as a property of one field. -/
def FarLine (X : Diagram S) (B c M γ W T r v : ℝ) (k : ℕ) (Y : AxisZ) : Prop :=
  ∀ (o : ZeroOption) (p : History), p.Valid Y o → InWindow X W T r p.first p.last →
    ∀ a b, p.On o a → p.On o b →
      let ρ := 1 + |(p.site b:ℝ)| / B ^ 2
      M * (1 + |(p.site a:ℝ)| / B ^ 2) < ρ →
        c * ρ - M * v ^ k * (max (ageBetween X p.first p.last) 1 / T) ^ γ ≤ historyCost X p / B

/-- A larger constant gives a weaker first line. -/
lemma LowerLine.weaken {v : ℝ} (H : LowerLine X B lam ε M₀ γ W T r v k Y) (hM : M₀ ≤ M)
    (hB : 0 ≤ B) (hv : 0 ≤ v) (hT : 0 < T) : LowerLine X B lam ε M γ W T r v k Y := by
  intro o p hp hw ρ hρ box
  refine le_trans (sub_le_sub_left ?_ _) (H o p hp hw ρ hρ box)
  have : 0 ≤ Real.log (2 + ρ) := Real.log_nonneg (by linarith)
  gcongr

/-- The path pays for the displacement between two of its visits, at the longest duration. -/
theorem visit_lower {v : ℝ} (hY : RegularAxis Y) (H : LowerLine X B lam ε M₀ γ W T r v k Y)
    (hl : 0 ≤ lam) (hε : ε ≤ 1) (hM : 0 ≤ M₀) (hB : 0 ≤ B) (hv : 0 ≤ v) (hT : 0 < T) (hγ : 0 ≤ γ)
    (hρ : 1 ≤ ρ) {o : ZeroOption} {p : History} (hp : p.Valid Y o)
    (hw : InWindow X W T r p.first p.last) (box : Box p o ((ρ - 1) * B ^ 2)) {d e : Layer}
    (hd : p.On o d) (he : p.On o e) :
    (1 - ε) * costShape X lam (W * T) ((p.site e:ℝ) - p.site d) -
      3 * (M₀ * B * (v + Real.log (2 + ρ)) ^ k *
        (max (ageBetween X p.first p.last) 1 / T) ^ γ) ≤ historyCost X p := by
  have hc : Cutting Y := (Shells.cuttingPlanarity Y hY).1
  have l0 : 0 ≤ Real.log (2 + ρ) := Real.log_nonneg (by linarith)
  have WT : 0 ≤ W * T := le_trans (mul_nonneg X.pos.le (sub_nonneg.2 (time_mono hp.2.2.1))) hw.2.2
  wlog hde : d ≤ e generalizing d e
  · have := this he hd (le_of_not_ge hde)
    rwa [← neg_sub (p.site e:ℝ), shape_neg X hl WT] at this
  set N := M₀ * B * (v + Real.log (2 + ρ)) ^ k * (max (ageBetween X p.first p.last) 1 / T) ^ γ
  -- the bound on one piece
  have piece {f g : Layer} (hf : p.On o f) (hg : p.On o g) (hfg : f ≤ g) :
      0 ≤ ageBetween X f g ∧ ageBetween X f g ≤ W * T ∧
      (1 - ε) * costShape X lam (ageBetween X f g) ((p.site g:ℝ) - p.site f) - N ≤
        historyCost X (p.restrict f g) := by
    obtain ⟨⟨hq, -, -⟩, -, fin⟩ := cut_endpoints hc hp hf hg hfg
    have m1 := mul_le_mul_of_nonneg_left (time_mono hf.2.1) X.pos.le
    have m2 := mul_le_mul_of_nonneg_left (time_mono hfg) X.pos.le
    have m3 := mul_le_mul_of_nonneg_left (time_mono hg.2.2) X.pos.le
    have len : ageBetween X f g ≤ ageBetween X p.first p.last := by
      unfold ageBetween
      linarith
    have low := H o (p.restrict f g) hq
      ⟨hw.1.trans m1, m3.trans hw.2.1, len.trans hw.2.2⟩ ρ hρ (cut_box hc hp hf hg box)
    dsimp only at low
    rw [fin] at low
    change (1 - ε) * costShape X lam (ageBetween X f g) ((p.site g:ℝ) - (p.site f:ℤ)) -
      M₀ * B * (v + Real.log (2 + ρ)) ^ k * (max (ageBetween X f g) 1 / T) ^ γ ≤ _ at low
    refine ⟨?_, len.trans hw.2.2, le_trans (sub_le_sub_left ?_ _) low⟩
    · unfold ageBetween
      linarith
    · change _ ≤ M₀ * B * (v + Real.log (2 + ρ)) ^ k *
        (max (ageBetween X p.first p.last) 1 / T) ^ γ
      gcongr
  obtain ⟨g1, -, p1⟩ := piece (on_first hp) hd hd.2.1
  obtain ⟨g2, g2', p2⟩ := piece hd he hde
  obtain ⟨g3, -, p3⟩ := piece he (on_last hp) he.2.2
  have split : historyCost X p = historyCost X (p.restrict p.first d) +
      historyCost X (p.restrict d e) + historyCost X (p.restrict e p.last) := by
    simp only [cost_physical]
    rw [cost_three hc hp hd he hde]
    ring
  have e0 : 0 ≤ 1 - ε := by linarith
  have s1 := mul_nonneg e0 (shape_nonneg X ((p.site d:ℝ) - p.site p.first) hl g1)
  have s3 := mul_nonneg e0 (shape_nonneg X ((p.site p.last:ℝ) - p.site e) hl g3)
  have s2 := mul_le_mul_of_nonneg_left
    (shape_anti X ((p.site e:ℝ) - p.site d) hl g2 g2') e0
  linarith

/-- The constant of the far-site bound. -/
def farFactor (M₀ K₁ R W : ℝ) : ℝ := 3 * M₀ * K₁ + 2 * R * W ^ 2 + 4

/-- **The second line of E:mix-59** from the first line. K₁ is the constant with which a small
multiple of the distance absorbs the logarithm. -/
theorem nested_far {v K₁ : ℝ} (hY : RegularAxis Y) (sl : Slow A t₀) (g : Grows A t₀ a K)
    (pr : Priced X A t₀ qs lam c R) (hc : 0 < c) (hR : 1 ≤ R) (hε : ε < 1 / 4) (hM : 1 ≤ M₀)
    (hγ : 0 ≤ γ) (hW : 1 ≤ W) (hT : t₀ ≤ T) (hv : 1 ≤ v) (hK₁ : 1 ≤ K₁)
    (ab : ∀ V r : ℝ, 1 ≤ V → 0 ≤ r → (1 * (V + Real.log (2 + r))) ^ k ≤
      K₁ * V ^ k + c / (48 * M₀ * W * W ^ γ) * r)
    (H : LowerLine X (A T) lam ε M₀ γ W T r v k Y) :
    FarLine X (A T) (c / (16 * W)) (farFactor M₀ K₁ R W) γ W T r v k Y := by
  intro o p hp hw d b hd hb ρb hfar
  have t1 := g.first
  have T0 : 0 < T := by linarith
  have T1 : 1 ≤ W * T := one_le_mul_of_one_le_of_one_le hW (t1.trans hT)
  have hWT : T ≤ W * T := le_mul_of_one_le_left T0.le hW
  have B1 := g.one T hT
  have win := sl.window g hT hW
  have B2 := g.one _ (hT.trans hWT)
  obtain ⟨e, he, box⟩ := farthest hp
  have hbe : |(p.site b:ℝ)| ≤ |(p.site e:ℝ)| := box b hb
  obtain ⟨B, hB⟩ : ∃ B, B = A T := ⟨_, rfl⟩
  rw [← hB] at B1 win H ⊢
  have hfar' : farFactor M₀ K₁ R W * (1 + |(p.site d:ℝ)| / B ^ 2) <
      1 + |(p.site b:ℝ)| / B ^ 2 := by rw [hB]; exact hfar
  obtain ⟨w, hwe⟩ : ∃ w, w = |(p.site e:ℝ)| := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = |(p.site d:ℝ)| := ⟨_, rfl⟩
  rw [← hwe] at hbe box
  rw [← hx] at hfar'
  have B0 : 0 < B := by linarith
  have w0 : 0 ≤ w := hwe ▸ abs_nonneg _
  have x0 : 0 ≤ x := hx ▸ abs_nonneg _
  obtain ⟨ω, hω⟩ : ∃ ω, ω = w / B ^ 2 := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = x / B ^ 2 := ⟨_, rfl⟩
  have ew : ω * B ^ 2 = w := by rw [hω]; field_simp
  have ex : ξ * B ^ 2 = x := by rw [hξ]; field_simp
  have ω0 : 0 ≤ ω := hω ▸ by positivity
  have ξ0 : 0 ≤ ξ := hξ ▸ by positivity
  have hbω : |(p.site b:ℝ)| / B ^ 2 ≤ ω := by rw [hω]; gcongr
  -- the given visit is near and the farthest site is far
  have F4 : 2 * R * W ^ 2 + 4 ≤ farFactor M₀ K₁ R W := by
    unfold farFactor
    have : 0 ≤ 3 * M₀ * K₁ := by positivity
    linarith
  have far : (2 * R * W ^ 2 + 4) * (1 + ξ) < 1 + ω := by
    rw [← hξ] at hfar'
    have := mul_le_mul_of_nonneg_right F4 (show 0 ≤ 1 + ξ by linarith)
    linarith
  have RW : 0 ≤ 2 * R * W ^ 2 := by positivity
  have f1 : 4 * ξ ≤ ω := by linarith [mul_nonneg RW ξ0]
  have f2 : 2 * R * W ^ 2 + 3 ≤ ω := by linarith [mul_nonneg RW ξ0]
  -- the bound for the displacement
  have hbox : Box p o ((1 + ω - 1) * B ^ 2) := by
    rw [add_sub_cancel_left, ew]
    exact box
  have low := visit_lower hY H pr.slope (by linarith) (by linarith) B0.le (by linarith) T0 hγ
    (by linarith : 1 ≤ 1 + ω) hp hw hbox hd he
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = costShape X lam (W * T) ((p.site e:ℝ) - p.site d) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (max (ageBetween X p.first p.last) 1 / T) ^ γ := ⟨_, rfl⟩
  rw [← hΦ, ← hθ] at low
  have θ0 : 0 ≤ θ := hθ ▸ by positivity
  have θ1 : θ ≤ W ^ γ := by
    rw [hθ]
    refine Real.rpow_le_rpow (by positivity) ?_ hγ
    rw [div_le_iff₀ T0]
    exact max_le hw.2.2 T1
  have dist : 3 / 4 * w ≤ |(p.site e:ℝ) - p.site d| := by
    have h1 := abs_sub_abs_le_abs_sub (p.site e:ℝ) (p.site d)
    rw [← hwe, ← hx] at h1
    have h2 : 4 * x ≤ w := by
      rw [← ew, ← ex]
      linarith [mul_le_mul_of_nonneg_right f1 (show 0 ≤ B ^ 2 by positivity)]
    linarith
  -- the shape pays for it
  have gain : c * (1 + ω) * B / (4 * W) ≤ Φ := by
    have m : max (W * T) t₀ = W * T := max_eq_left (hT.trans hWT)
    have h1 := pr.gain (W * T) ((p.site e:ℝ) - p.site d) (by linarith) (by
      rw [m]
      refine le_trans ?_ dist
      calc R * A (W * T) ^ 2 ≤ R * (W * B) ^ 2 := by gcongr
        _ = R * W ^ 2 * B ^ 2 := by ring
        _ ≤ 3 / 4 * ω * B ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 3 / 4 * w := by rw [mul_assoc, ew])
    rw [m, ← hΦ] at h1
    have Φ0 : 0 ≤ Φ := hΦ ▸ shape_nonneg X _ pr.slope (by linarith)
    have h2 : c * (3 / 4 * w) ≤ Φ * (W * B) :=
      (mul_le_mul_of_nonneg_left dist hc.le).trans (h1.trans (by gcongr))
    rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ B0
    calc c * (1 + ω) * B * B = c * ((1 + ω) * B ^ 2) := by ring
      _ ≤ c * (3 * ω * B ^ 2) := by gcongr; linarith
      _ = 4 * (c * (3 / 4 * w)) := by rw [← ew]; ring
      _ ≤ 4 * (Φ * (W * B)) := by gcongr
      _ = _ := by ring
  -- a part of it absorbs the logarithm
  have abs' := ab v (1 + ω) hv (by linarith)
  rw [one_mul] at abs'
  obtain ⟨L, hL⟩ : ∃ L, L = (v + Real.log (2 + (1 + ω))) ^ k := ⟨_, rfl⟩
  rw [← hL] at low abs'
  have err : 3 * (M₀ * B * L * θ) ≤
      3 * M₀ * K₁ * v ^ k * θ * B + c * (1 + ω) / (16 * W) * B := by
    calc 3 * (M₀ * B * L * θ)
        ≤ 3 * (M₀ * B * (K₁ * v ^ k + c / (48 * M₀ * W * W ^ γ) * (1 + ω)) * θ) := by gcongr
      _ = 3 * M₀ * K₁ * v ^ k * θ * B +
          3 * M₀ * B * (c / (48 * M₀ * W * W ^ γ) * (1 + ω)) * θ := by ring
      _ ≤ 3 * M₀ * K₁ * v ^ k * θ * B +
          3 * M₀ * B * (c / (48 * M₀ * W * W ^ γ) * (1 + ω)) * W ^ γ := by gcongr
      _ = _ := by field_simp; ring
  have big : 3 * M₀ * K₁ * v ^ k * θ ≤ farFactor M₀ K₁ R W * v ^ k * θ := by
    have : 3 * M₀ * K₁ ≤ farFactor M₀ K₁ R W := by unfold farFactor; linarith
    gcongr
  have Φ0 : 0 ≤ Φ := le_trans (by positivity) gain
  have most : 3 / 4 * Φ ≤ (1 - ε) * Φ := mul_le_mul_of_nonneg_right (by linarith) Φ0
  have hρb : ρb ≤ 1 + ω := by
    change 1 + |(p.site b:ℝ)| / A T ^ 2 ≤ 1 + ω
    rw [← hB]
    linarith
  rw [← hθ, le_div_iff₀ B0]
  have q1 : c / (16 * W) * ρb * B ≤ c / (16 * W) * (1 + ω) * B := by gcongr
  have q2 := mul_le_mul_of_nonneg_right big B0.le
  have q3 : c * (1 + ω) * B / (4 * W) = 4 * (c / (16 * W) * (1 + ω) * B) := by field_simp; ring
  have q4 : c * (1 + ω) / (16 * W) * B = c / (16 * W) * (1 + ω) * B := by ring
  have q5 : 0 ≤ c / (16 * W) * (1 + ω) * B := by positivity
  rw [q3] at gain
  rw [q4] at err
  linarith

/-- **The first two lines of E:mix-59 with uniform constants.** They hold for every T from t₀ on and
every radius r ≥ 1, with one constant M for both. -/
theorem uniform_lower_far (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v})
    (hl : UniformSupportLines.{v}) :
    ∃ a t₁ : ℝ, 0 < a ∧ 1 ≤ t₁ ∧ ∀ (t₀ ε rs C : ℝ) (k : ℕ), 1 ≤ t₀ → 0 < ε → ε < 1 / 4 →
      t₀ ≤ rs → t₁ ≤ rs → 1 ≤ C → ∀ κ W : ℝ, 0 < κ → κ * k ≤ a / 2 → 1 ≤ W →
        ∃ M c : ℝ, 1 ≤ M ∧ 0 < c ∧
          ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ),
            ScaleFrom X t₀ A → ∀ lam : ℝ, Supports X (A rs ^ 2 / rs) lam → ∀ Y : AxisZ,
              RegularAxis Y → ∀ G Z r T : ℝ, 1 ≤ Z → 1 ≤ r → t₀ ≤ T →
                (∀ I, ShellBound X A t₀ (A rs ^ 2 / rs) lam ε C G k I
                  (shellAllowance κ Z r (span I)) Y) →
                LowerLine X (A T) lam ε M (a / 4) W T r (shellAllowance κ Z r T) k Y ∧
                  FarLine X (A T) c M (a / 4) W T r (shellAllowance κ Z r T) k Y := by
  obtain ⟨a, t₁, ha, ht₁, low⟩ := uniform_lower hr hl
  obtain ⟨t₂, price⟩ := uniform_price hs hr hl
  obtain ⟨a', _, grow⟩ := uniform_grows hr
  refine ⟨a, max t₁ t₂, ha, ht₁.trans (le_max_left _ _),
    fun t₀ ε rs C k h0 h1 h2 h3 h4 hC κ W hκ hk hW => ?_⟩
  obtain ⟨M₀, hM, low⟩ := low t₀ ε rs C k h0 h1 h2 h3 ((le_max_left _ _).trans h4) hC κ W hκ hk hW
  obtain ⟨c, R, hc, hR, price⟩ := price t₀ rs h0 h3 ((le_max_right _ _).trans h4)
  obtain ⟨K, _, grow⟩ := grow t₀ h0
  obtain ⟨K₁, hK₁, ab⟩ := absorb k (B := 1) (δ := c / (48 * M₀ * W * W ^ (a / 4))) le_rfl
    (by positivity)
  have big : M₀ ≤ farFactor M₀ K₁ R W := by
    unfold farFactor
    have e1 : M₀ * 1 ≤ M₀ * K₁ := by gcongr
    have e2 : 0 ≤ 2 * R * W ^ 2 := by positivity
    linarith
  refine ⟨farFactor M₀ K₁ R W, c / (16 * W), hM.trans big, by positivity, ?_⟩
  intro S _ X A hA lam hlam Y hY G Z r T hZ hr' hT H
  have T0 : 0 < T := by linarith
  have line : LowerLine X (A T) lam ε M₀ (a / 4) W T r (shellAllowance κ Z r T) k Y :=
    fun o p hp hw ρ hρ box => low S X A hA lam hlam Y hY G Z r T hZ hr' hT H o p hp hw ρ hρ box
  have v1 := allowance_ge hκ hZ (by linarith : 0 < r) T0
  have g := grow S X A hA
  exact ⟨line.weaken big (by linarith [g.one T hT]) (by linarith) T0,
    nested_far hY (scale_slow h0 hA) g (price S X A hA lam hlam) hc hR h2 hM (by positivity) hW hT
      v1 hK₁ ab line⟩

end TetrominoDeposition.Mix.Shell
