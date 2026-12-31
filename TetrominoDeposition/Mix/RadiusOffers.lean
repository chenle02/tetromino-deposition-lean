/-
Le Chen. L:mix-shell-offers: a path that competes in a list with offers and visits the box is
controlled there. Its whole range follows from an ordinary return at its start. L:mix-a49
bounds the cost on a piece of length at most 2 T r around the time window. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RadiusEnds
public import TetrominoDeposition.Shells.Variables.Central
public import TetrominoDeposition.Shells.Variables.Descent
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
  {a b c d e l u : Layer} {A : ℝ → ℝ}
  {qs lam ε M f γ W r s₀ S₁ N κ Z B₀ C t₁ α₀ R s t h K T L δ η K₁ B₁ D : ℝ} {m m₁ k : ℕ}

/-- The range of an offered path, in units of V^k A² at its whole length. -/
def freeRange (M f C W D : ℝ) (k : ℕ) (K : ℝ) : ℝ :=
  M * (1 + K) + (1 + 2 * (C * W) + M * (1 + 2 * D * (1 + K)) ^ k + M) / f

/-- The cap of the cost on the piece around the time window. -/
def freeCost (Z T κ B₁ : ℝ) (m₁ k : ℕ) : ℝ := B₁ * (Z * (2 * T) ^ κ) ^ (k * m₁) * (2 * T)

namespace Field

section
variable (g : Field X Y A qs lam ε M f γ W r s₀ S₁ N κ Z B₀ C t₁ α₀ R m k)
include g

lemma qs_pos : 0 < qs := by
  refine lt_of_le_of_lt ?_ (g.width _ le_rfl)
  have := g.B₀_two
  have := g.one_le (le_refl s₀)
  positivity

/-- **The whole range** of an offered path. -/
lemma free_range (hD : 1 ≤ D) (hlog : RangeLog M f (C * W) κ D m k) (hK : 1 ≤ K)
    (hoff : Offered Y o (rawSpeed X) (A r / X.d) p)
    (hlo : r ≤ ageBetween X p.first p.last) (hhi : ageBetween X p.first p.last ≤ S₁)
    (h₁ : time p.first ≤ 0) (h₂ : 0 ≤ time p.last) (hN : |(p.start:ℝ)| ≤ N)
    (hc : p.On o c) (hs : |(p.site c:ℝ)| ≤ K * A r ^ 2) (he : p.On o e) :
    |(p.site e:ℝ)| ≤ freeRange M f C W D k K *
      shellAllowance κ Z r (ageBetween X p.first p.last) ^ k *
        A (ageBetween X p.first p.last) ^ 2 := by
  have hp := hoff.1
  have n := g.near
  have hr0 : 0 < r := by linarith [n.r]
  generalize hT₀ : ageBetween X p.first p.last = T₀ at *
  have hsT := g.r_ge.trans hlo
  have hT1 := g.one_le hsT
  have hA := g.A_one hsT
  have hA0 : 0 < A T₀ := by linarith
  have hA2 : 0 < A T₀ ^ 2 := by positivity
  have hAr : A r ≤ A T₀ := scale_le hr0.le hlo (g.scale r g.r_ge) (g.scale _ hsT)
  have hv := g.budget hsT
  have hM := g.M_one; have hC := g.C_one; have hW := g.W_two; have hf := g.f_pos
  have hα := X.pos.le
  let v := shellAllowance κ Z r T₀
  have hw : InWindow X W T₀ r p.first p.last := by
    have e₁ := mul_nonpos_of_nonneg_of_nonpos hα h₁
    have e₂ := mul_nonneg hα h₂
    have e₃ : T₀ ≤ W * max T₀ r := by
      calc T₀ ≤ 1 * T₀ := (one_mul _).ge
        _ ≤ _ := mul_le_mul (by linarith) (le_max_left _ _) (by linarith) (by linarith)
    rw [age_sub] at hT₀
    refine ⟨by linarith, by linarith, ?_⟩
    rw [age_sub, hT₀]; nlinarith
  have hw' : InWindow X W T₀ r (Variables.ordinary p.first) (Variables.ordinary p.last) := by
    obtain ⟨g₁, g₂, g₃⟩ := hw
    refine ⟨by rwa [ordinary_time], by rwa [ordinary_time], ?_⟩
    unfold ageBetween at g₃ ⊢
    rwa [ordinary_time, ordinary_time]
  have hage : ageBetween X (Variables.ordinary p.first) (Variables.ordinary p.last) = T₀ := by
    unfold ageBetween at hT₀ ⊢
    rwa [ordinary_time, ordinary_time]
  let l := |(p.start:ℝ)| / A T₀ ^ 2
  have hl : 0 ≤ l := by positivity
  obtain ⟨q, hq, hcost⟩ := g.connect (G := 0) (l := l) (x := p.start) (y := p.start) hsT hhi
    (Variables.ordinary_layer hp.1) (Variables.ordinary_layer hp.2.1) hw'
      (by rw [hage]; nlinarith) le_rfl hN hN
    (by simp) (by simpa using g.qs_pos) (by rw [max_self]; simp only [l]; field_simp; exact le_rfl)
    (by rw [hage]; exact hsT)
  simp only [zero_mul, add_zero, one_pow, mul_one] at hcost
  have hcp : historyCost X p ≤ historyCost X q + A r := by
    have h3 := hoff.2 q hq.1 hq.2.1
    rw [raw_cost, raw_cost]
    have h4 := mul_le_mul_of_nonneg_left h3 X.d_pos.le
    rw [mul_add, mul_div_cancel₀ _ X.d_pos.ne'] at h4
    exact h4
  let P := (v + Real.log (3 + l)) ^ k
  have hl3 : 0 ≤ Real.log (3 + l) := Real.log_nonneg (by linarith)
  have hP : 0 ≤ P := by positivity
  let Q := 1 + 2 * (C * W) + M * P
  have hQ : 0 ≤ Q := by positivity
  have hfull : historyCost X (p.restrict p.first p.last) ≤ Q * A T₀ := by
    rw [full_cut hp]
    calc _ ≤ (2 * C * W + M * P) * A T₀ + A T₀ := by linarith
      _ = _ := by simp only [Q]; ring
  let R' := M * (1 + K * A T₀ ^ 2 / A T₀ ^ 2) + (Q + M * v ^ k) / f
  have hrange : ∀ e, p.On o e → 1 + |(p.site e:ℝ)| / A T₀ ^ 2 ≤ R' := fun e he =>
    range_le (g.bound T₀ hsT hhi) g.cut hT1 g.γ_pos hM hf hA0 (by linarith) hp (on_first hp)
      (on_last hp) hp.2.2.1 hw hT₀.le hQ hfull hc hc.2.1 hc.2.2
      (hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [n.A]) hAr 2)
        (by linarith)))
      he he.2.1 he.2.2
  have hK' : K * A T₀ ^ 2 / A T₀ ^ 2 = K := by field_simp
  have hρ : 1 + l ≤ R' := by
    have := hrange _ (on_first hp)
    rwa [at_first hp] at this
  have hexp : 1 ≤ Real.exp (v / κ) :=
    Real.one_le_exp (div_nonneg (by linarith) g.κ_pos.le)
  have hR := hlog K v 0 (1 + K) (1 + l) R' hK hv le_rfl (by linarith) hρ
    (le_mul_of_one_le_right (by linarith) hexp) (by
      simp only [R', hK', Q, P, add_zero, one_pow, mul_one]
      rw [show 2 + (1 + l) = 3 + l by ring])
  have hvk : 1 ≤ v ^ k := one_le_pow₀ hv
  have hPv : P ≤ (1 + 2 * D * (1 + K)) ^ k * v ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by linarith) ?_ k
    have h3 : Real.log (3 + l) ≤ Real.log (2 + R') := Real.log_le_log (by linarith) (by linarith)
    have h4 : Real.log (2 + 0) ≤ v := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 + 0 by norm_num)
      linarith
    have h5 : D * (1 + K) * (v + Real.log (2 + 0)) ≤ D * (1 + K) * (v + v) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc v + Real.log (3 + l) ≤ v + D * (1 + K) * (v + v) := by linarith
      _ = _ := by ring
  have hR'' : R' ≤ freeRange M f C W D k K * v ^ k := by
    have h3 : 0 ≤ M * (1 + K) := by positivity
    have h4 : 0 ≤ 1 + 2 * (C * W) := by positivity
    have h5 : Q + M * v ^ k ≤
        (1 + 2 * (C * W) + M * (1 + 2 * D * (1 + K)) ^ k + M) * v ^ k := by
      have := mul_le_mul_of_nonneg_left hPv (show 0 ≤ M by linarith)
      have := le_mul_of_one_le_right h4 hvk
      simp only [Q]; linarith
    have h6 := div_le_div_of_nonneg_right h5 hf.le
    have h7 := le_mul_of_one_le_right h3 hvk
    simp only [R', hK', freeRange]
    calc _ ≤ M * (1 + K) * v ^ k +
          (1 + 2 * (C * W) + M * (1 + 2 * D * (1 + K)) ^ k + M) * v ^ k / f := add_le_add h7 h6
      _ = _ := by ring
  rw [← div_le_iff₀ hA2]
  linarith [hrange e he]

/-- **L:mix-shell-offers** in the units of `UniformGoodRadius`. -/
lemma offered (hD : 1 ≤ D) (hlog : RangeLog M f (C * W) κ D m k) (hK : 1 ≤ K) (hKK : K ≤ K₁)
    (hKF : 2 * freeRange M f C W D k K ≤ K₁) (hT : 1 ≤ T) (hTW : 3 * T ≤ W) (hB₁ : 1 ≤ B₁)
    (nest : NestedAt X Y A W r s₀ S₁ N κ Z K₁ B₁ m₁ k)
    (hN : ∀ s, r ≤ s → s ≤ S₁ →
      freeRange M f C W D k K * shellAllowance κ Z r s ^ k * A s ^ 2 ≤ N)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsm : s₀ ≤ δ * r) (h₁ : (R * δ ^ α₀) ^ 2 ≤ η)
    (h₂ : C * (4 * pieceCost M f γ W Z k K (freeCost Z T κ B₁ m₁ k)) * (R * δ ^ α₀) ≤ η)
    (h₃ : range M f γ W Z k K (freeCost Z T κ B₁ m₁ k) ≤ L)
    (h₄ : pieceCost M f γ W Z k K (freeCost Z T κ B₁ m₁ k) ≤ L)
    (hoff : Offered Y o (rawSpeed X) (A r / X.d) p)
    (hlo : r ≤ ageBetween X p.first p.last) (hhi : ageBetween X p.first p.last ≤ S₁)
    (hfirst : time p.first ≤ 0) (hlast : 0 ≤ time p.last) (hstart : |(p.start:ℝ)| ≤ N)
    (hvisit : Visit p o (T * (r / X.α)) (K * A r ^ 2)) :
    Controlled p o (rawSpeed X) (T * (r / X.α)) (L * A r ^ 2) (L * (A r / X.d))
      (δ * (r / X.α)) (η * A r ^ 2) := by
  have hp := hoff.1
  have n := g.near
  have hr0 : 0 < r := by linarith [n.r]
  have hA : 0 < A r := by linarith [n.A]
  have hα := X.pos
  have hW := g.W_two
  have hrα : 0 < r / X.α := by positivity
  obtain ⟨c, hc, hct, hcs⟩ := hvisit
  obtain ⟨l, u, z⟩ := central_exists hp (by positivity) hc hct
  have hcl := z.keep c hc hct
  have hTr : r ≤ 2 * T * r := by nlinarith
  -- the piece around the time window
  obtain ⟨a, b, ar, hab, hab'⟩ : ∃ a b, Around p o l u a b ∧ r ≤ ageBetween X a b ∧
      ageBetween X a b ≤ 2 * T * r := by
    rcases le_total (ageBetween X p.first p.last) (2 * T * r) with h | h
    · exact ⟨_, _, z.full hp, hlo, h⟩
    · obtain ⟨a, b, h₁, -, -, h₂⟩ := (z.full hp).inside z.toCore (t := 2 * (T * (r / X.α)))
        z.short (by
          unfold ageBetween at h
          unfold elapsed
          refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h) hα
          field_simp)
      have e : ageBetween X a b = 2 * T * r := by
        unfold ageBetween; unfold elapsed at h₂
        rw [h₂]; field_simp
      exact ⟨a, b, h₁, e ▸ hTr, e.le⟩
  have hle := ar.le z.toCore
  have hac : a ≤ c := ar.lo.trans hcl.1
  have hcb : c ≤ b := hcl.2.trans ar.hi
  have hct' := abs_le.1 ((near_time X).1 hct)
  have e₁ := mul_le_mul_of_nonneg_left (time_mono hac) hα.le
  have e₂ := mul_le_mul_of_nonneg_left (time_mono hcb) hα.le
  have hTWr := mul_le_mul_of_nonneg_right hTW hr0.le
  have hab₀ := hab'
  rw [age_sub] at hab'
  have whole := fun e he => g.free_range (e := e) hD hlog hK hoff hlo hhi hfirst hlast hstart hc
    hcs he
  have near : NearLeast X A r K₁ N true o Y p a b :=
    { valid := hp
      start := ar.left
      finish := ar.right
      visit := ⟨c, hc, hac, hcb, le_trans hcs (mul_le_mul_of_nonneg_right hKK (sq_nonneg _))⟩
      sites := fun e he => (whole e he).trans (hN _ hlo hhi)
      least := fun a' b' ha' hb' h₁ h₂ q hq => by
        have ar' : Around p o l u a' b' := ⟨ha', hb', h₁.trans ar.lo, ar.hi.trans h₂⟩
        have hout := z.outside ar'
        have h3 := offered_piece g.cut hoff ha' hb' (ar'.le z.toCore) hout.1 hout.2
          (by simpa [Replaces] using hq)
        have h4 : ageBetween X a b ≤ ageBetween X a' b' := by
          have e₁ := mul_le_mul_of_nonneg_left (time_mono h₁) hα.le
          have e₂ := mul_le_mul_of_nonneg_left (time_mono h₂) hα.le
          rw [age_sub, age_sub]; linarith
        have h5 := scale_le hr0.le (hab.trans h4) (g.scale r g.r_ge)
          (g.scale _ (g.r_ge.trans (hab.trans h4)))
        have h6 := mul_le_mul_of_nonneg_left h3 X.d_pos.le
        rw [mul_add, mul_div_cancel₀ _ X.d_pos.ne', ← raw_cost, ← raw_cost] at h6
        linarith }
  have hsab := g.r_ge.trans hab
  have hcost := (nest true o p a b near hhi hsab
    ⟨by
      have : 3 * T * r ≤ W * max (ageBetween X a b) r :=
        hTWr.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      linarith, by
      have : 3 * T * r ≤ W * max (ageBetween X a b) r :=
        hTWr.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      linarith, le_mul_of_one_le_left (by linarith) (by linarith)⟩ (by
      have h3 := whole _ (on_last hp)
      have h4 := whole _ (on_first hp)
      rw [at_first hp] at h4
      let V := shellAllowance κ Z r (ageBetween X p.first p.last)
      have hV : 0 ≤ V ^ k := by
        have := g.budget (g.r_ge.trans hlo)
        positivity
      calc _ ≤ |(p.finish:ℝ)| + |(p.start:ℝ)| := abs_sub _ _
        _ ≤ 2 * freeRange M f C W D k K * V ^ k * A (ageBetween X p.first p.last) ^ 2 := by
          have h3' : |(p.finish:ℝ)| ≤ _ := h3
          linarith
        _ ≤ _ := by gcongr)).2
  have hVb : shellAllowance κ Z r (ageBetween X a b) ≤ Z * (2 * T) ^ κ := by
    unfold shellAllowance
    have h0 : 0 < ageBetween X a b := by linarith
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (max_le ?_ ?_)
      g.κ_pos.le) (by linarith [g.Z_one])
    · exact (div_le_iff₀ hr0).2 hab₀
    · exact ((div_le_one h0).2 hab).trans (by linarith)
  have hcap : historyCost X (p.restrict a b) ≤ freeCost Z T κ B₁ m₁ k * A r := by
    have h3 := (g.grow g.r_ge hab (by linarith) hab₀).1
    have h4 := g.budget hsab
    have h5 := g.A_one hsab
    have hZ := g.Z_one
    calc _ ≤ _ := (abs_le.1 hcost).2
      _ ≤ B₁ * (Z * (2 * T) ^ κ) ^ (k * m₁) * (2 * T * A r) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hVb _)
          (by linarith)) h3 (by linarith) (by positivity)
      _ = _ := by unfold freeCost; ring
  have hcap0 : 0 ≤ freeCost Z T κ B₁ m₁ k := by
    have := g.Z_one
    unfold freeCost; positivity
  refine ar.control hp g.cut z.keep ?_
  refine g.control (by linarith) hcap0 (cut_valid g.cut hp ar.left ar.right hle)
    ⟨?_, ?_, ?_⟩ (c := c) ⟨hc.1, hac, hcb⟩ ?_ hcap hδ hδ1 hsm h₁ h₂ h₃ h₄ _
  · change -(W * max r r) ≤ X.α * time a
    rw [max_self]; linarith
  · change X.α * time b ≤ W * max r r
    rw [max_self]; linarith
  · change ageBetween X a b ≤ W * r
    linarith
  · rw [cut_site g.cut hp ar.left ar.right ⟨hac, hcb⟩]
    exact hcs

end

end Field

end TetrominoDeposition.Mix.Radii
