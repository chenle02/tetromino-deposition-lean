/-
Le Chen. L:mix-shell-ends: least connections over at least gap r, and how the least cost
changes when the two ends move. A short piece of the least path at each end, of length τ r, is
replaced by a new connection. L:mix-a49 bounds the displacement and the cost of the old piece.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RadiusLocal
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
  {a b c d e a' b' c' : Layer} {A : ℝ → ℝ}
  {qs lam ε M f γ W r s₀ S₁ N κ Z B₀ C t₁ α₀ R s t h K B T L δ η τ gap K₁ B₁ H : ℝ} {m m₁ k : ℕ}

/-- L:mix-a49 for one field, with the factor K₁ in the premises and B₁ in the bounds. -/
def NestedAt (X : Diagram S) (Y : AxisZ) (A : ℝ → ℝ) (W r s₀ S₁ N κ Z K₁ B₁ : ℝ) (m₁ k : ℕ) :
    Prop :=
  ∀ (plain : Bool) (o : ZeroOption) (p : History) (a b : Layer),
    NearLeast X A r K₁ N plain o Y p a b → ageBetween X p.first p.last ≤ S₁ →
    s₀ ≤ ageBetween X a b → InWindow X W (ageBetween X a b) r a b →
    |(p.finish:ℝ) - p.start| ≤ K₁ * shellAllowance κ Z r (ageBetween X p.first p.last) ^ k *
      A (ageBetween X p.first p.last) ^ 2 →
    |(p.site b:ℝ) - p.site a| ≤
        B₁ * shellAllowance κ Z r (ageBetween X a b) ^ k * A (ageBetween X a b) ^ 2 ∧
      |historyCost X (p.restrict a b)| ≤
        B₁ * shellAllowance κ Z r (ageBetween X a b) ^ (k * m₁) * A (ageBetween X a b)

/-- The cost of a connection at the radius. -/
def linkCost (C W M Z : ℝ) (m k : ℕ) (K : ℝ) : ℝ :=
  2 * C * W * (1 + 2 * K * W) ^ m + M * (Z + Real.log (3 + K)) ^ k

/-- The cost of the change at one end, in units of A at the length τ r, for the budget V. -/
def endCost (C W M B₁ H τ V : ℝ) (m m₁ k : ℕ) : ℝ :=
  2 * C * W * (1 + (B₁ * V ^ k + 1) * W) ^ m + M * (V + Real.log (3 + (H + 1) / τ)) ^ k +
    B₁ * V ^ (k * m₁)

lemma age_sub (X : Diagram S) (a b : Layer) :
    ageBetween X a b = X.α * time b - X.α * time a := mul_sub _ _ _

lemma time_move (X : Diagram S) (h : |time a - time b| ≤ δ * (r / X.α)) :
    |X.α * time a - X.α * time b| ≤ δ * r := by
  have hα := X.pos
  rw [← mul_sub, abs_mul, abs_of_pos hα, ← le_div_iff₀' hα, mul_div_assoc]
  exact h

namespace Field

section
variable (g : Field X Y A qs lam ε M f γ W r s₀ S₁ N κ Z B₀ C t₁ α₀ R m k)
include g

/-- A least connection between bounded ends, with its cost. -/
lemma least (hK : 0 ≤ K) (hT : 2 * T ≤ W) (hT0 : 0 ≤ T) (hgap : 0 < gap) (hW : 1 / gap ≤ W)
    (hsm : s₀ ≤ gap * r) (hN : K * A r ^ 2 ≤ N)
    (hslow : B₀ * (2 * K * W * (A r ^ 2 / r)) < qs) {i y : ℤ}
    (hsep : Separated o (r / X.α) (A r ^ 2) T K gap a c i y) :
    ∃ q, Endpoints Y o a c i y q ∧ Optimal Y o (rawSpeed X) q ∧
      LeastCost (Endpoints Y o a c i y) (rawSpeed X) ↑(q.cost (rawSpeed X)) ∧
      historyCost X q ≤ linkCost C W M Z m k K * A r ∧
      -(lowCost M Z k K * W ^ γ * A r) ≤ historyCost X q := by
  obtain ⟨ha, hc, hta, htc, hlen, hi, hy⟩ := hsep
  have n := g.near
  have hr := n.r
  have hr0 : 0 < r := by linarith
  have hw := window_of hT hr0.le hT0 ((near_time X).1 hta) ((near_time X).1 htc)
  have hage : gap * r ≤ ageBetween X a c := by
    rw [← mul_div_assoc, div_le_iff₀' X.pos] at hlen
    exact hlen
  have hlo : r ≤ W * ageBetween X a c := by
    have hWgap : 1 ≤ W * gap := (div_le_iff₀ hgap).1 hW
    calc r = 1 * r := (one_mul r).symm
      _ ≤ W * gap * r := mul_le_mul_of_nonneg_right hWgap hr0.le
      _ = W * (gap * r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hage (by linarith [g.W_two])
  obtain ⟨q, hq, hcost⟩ := g.connect (G := 2 * K) (l := K) g.r_ge g.r_le ha hc hw hlo
    (by linarith) (le_trans hi hN) (le_trans hy hN)
    ((abs_sub _ _).trans (by unfold nearSite at hi hy; linarith)) hslow (max_le hi hy)
    (hsm.trans hage)
  rw [g.budget_r] at hcost
  have hlow : ∀ z, Endpoints Y o a c i y z →
      -(lowCost M Z k K * W ^ γ * A r) ≤ historyCost X z := by
    rintro z ⟨⟨hz, rfl, rfl⟩, rfl, rfl⟩
    exact n.low_all hK hz hw (on_first hz) (by rw [at_first hz]; exact hi)
  obtain ⟨μ, hμ⟩ := least_of_bound (v := rawSpeed X)
    (v₁ := -(lowCost M Z k K * W ^ γ * A r) / X.d) ⟨q, hq⟩
    fun z hz => (le_cost X z).2 (hlow z hz)
  obtain ⟨z, hz, rfl, ho⟩ := optimum_of_least hμ
  refine ⟨z, hz, ho, hμ, ?_, hlow z hz⟩
  have hzq : z.cost (rawSpeed X) ≤ q.cost (rawSpeed X) := by
    obtain ⟨⟨_, rfl, rfl⟩, rfl, rfl⟩ := hz
    exact ho q hq
  refine le_trans ?_ hcost
  rw [raw_cost, raw_cost]
  exact mul_le_mul_of_nonneg_left hzq X.d_pos.le

/-- **A moved piece.** The piece of a least path from a to b has the length τ r and visits the box.
The new piece has ends that are close to the old ones. -/
lemma move (hB₁ : 1 ≤ B₁) (hK : 0 ≤ K) (hKK : K ≤ K₁) (hKW : 2 * K * W ≤ K₁)
    (hH : 0 ≤ H) (hT : 2 * T ≤ W) (hW : 1 / gap ≤ W) (hgap : 0 < gap)
    (nest : NestedAt X Y A W r s₀ S₁ N κ Z K₁ B₁ m₁ k)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 ≤ δ) (hδτ : 4 * δ ≤ τ) (hsm : 2 * s₀ ≤ τ * r)
    (hS : W * r ≤ S₁) (hN : (H + 1) * A r ^ 2 ≤ N)
    (hslow : B₀ * ((B₁ * (Z * (1 / τ) ^ κ) ^ k + 1) * W * (A (τ * r) ^ 2 / (τ * r))) < qs)
    (hsmall : endCost C W M B₁ H τ (Z * (1 / τ) ^ κ) m m₁ k * (R * τ ^ α₀) ≤ η)
    (hp : p.Valid Y o) (hopt : Optimal Y o (rawSpeed X) p)
    (hfirst : |X.α * time p.first| ≤ T * r) (hlast : |X.α * time p.last| ≤ T * r)
    (hlen : gap * r ≤ ageBetween X p.first p.last)
    (hs : |(p.start:ℝ)| ≤ K * A r ^ 2) (he : |(p.finish:ℝ)| ≤ K * A r ^ 2)
    (hsites : ∀ z, p.On o z → |(p.site z:ℝ)| ≤ H * A r ^ 2)
    (ha : p.On o a) (hb : p.On o b) (hab : a ≤ b) (hage : ageBetween X a b = τ * r)
    (hvisit : ∃ z, p.On o z ∧ a ≤ z ∧ z ≤ b ∧ |(p.site z:ℝ)| ≤ K * A r ^ 2)
    (ha' : IsLayer o a') (hb' : IsLayer o b') (hta' : |X.α * time a'| ≤ T * r)
    (htb' : |X.α * time b'| ≤ T * r) (hda : |X.α * time a - X.α * time a'| ≤ δ * r)
    (hdb : |X.α * time b - X.α * time b'| ≤ δ * r) {x y : ℤ}
    (hx : |(p.site a:ℝ) - x| ≤ δ * A r ^ 2) (hy : |(p.site b:ℝ) - y| ≤ δ * A r ^ 2) :
    ∃ q, Endpoints Y o a' b' x y q ∧
      historyCost X q ≤ historyCost X (p.restrict a b) + η * A r := by
  have n := g.near
  have hr := n.r
  have hr0 : 0 < r := by linarith
  have hW2 := g.W_two
  have hα := X.pos.le
  have hs0 : s₀ ≤ τ * r := by linarith [g.one_le le_rfl]
  have hs1 := g.one_le hs0
  have hrr : τ * r ≤ r := mul_le_of_le_one_left hr0.le hτ1
  have hA : 0 < A r := by linarith [n.A]
  have hAs : 0 < A (τ * r) := by linarith [g.A_one hs0]
  have hδ1 : δ ≤ 1 := by linarith
  have hAA : A r ^ 2 ≤ 1 / τ * A (τ * r) ^ 2 :=
    (g.grow hs0 hrr ((one_le_div hτ).2 hτ1) (by rw [← mul_assoc]; field_simp; exact le_rfl)).2
  have fa := abs_le.1 hfirst
  have fl := abs_le.1 hlast
  have ta := mul_le_mul_of_nonneg_left (time_mono ha.2.1) hα
  have tb := mul_le_mul_of_nonneg_left (time_mono hb.2.2) hα
  have hTW : T * r ≤ W * max (τ * r) r := by
    have h0 : 0 ≤ T * r := (abs_nonneg _).trans hfirst
    calc T * r ≤ W * r := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  have hWs : 2 * (τ * r) ≤ W * (τ * r) := mul_le_mul_of_nonneg_right hW2 (by linarith)
  -- the old piece
  have hT₀ : ageBetween X p.first p.last ≤ S₁ := by
    have := mul_le_mul_of_nonneg_right hT hr0.le
    rw [age_sub]; linarith
  have near : NearLeast X A r K₁ N false o Y p a b :=
    { valid := hp
      start := ha
      finish := hb
      visit := by
        obtain ⟨z, h₁, h₂, h₃, h₄⟩ := hvisit
        exact ⟨z, h₁, h₂, h₃, h₄.trans (mul_le_mul_of_nonneg_right hKK (sq_nonneg _))⟩
      sites := fun z hz => by
        refine (hsites z hz).trans (le_trans ?_ hN)
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      least := fun u w hu hw hu' hw' q hq => by
        have h1 := least_piece g.cut hp hopt hu hw (hu'.trans (hab.trans hw'))
          (by simpa [Replaces] using hq)
        have h2 : s₀ ≤ ageBetween X u w := by
          have e₁ := mul_le_mul_of_nonneg_left (time_mono hu') hα
          have e₂ := mul_le_mul_of_nonneg_left (time_mono hw') hα
          rw [age_sub] at hage ⊢; linarith
        rw [raw_cost, raw_cost]
        linarith [mul_le_mul_of_nonneg_left h1 X.d_pos.le, g.A_one h2] }
  have hsm₀ : s₀ ≤ ageBetween X p.first p.last := by
    rw [age_sub] at hage ⊢; linarith
  have hstart : |(p.finish:ℝ) - p.start| ≤
      K₁ * shellAllowance κ Z r (ageBetween X p.first p.last) ^ k *
        A (ageBetween X p.first p.last) ^ 2 := by
    let T₀ := ageBetween X p.first p.last
    have hAT : A r ^ 2 ≤ W * A T₀ ^ 2 := by
      have hAT₀ := g.A_one hsm₀
      rcases le_total r T₀ with h | h
      · exact (pow_le_pow_left₀ hA.le
          (scale_le hr0.le h (g.scale r g.r_ge) (g.scale T₀ hsm₀)) 2).trans
          (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
      · refine (g.grow hsm₀ h (by linarith) ?_).2
        have hWgap : 1 ≤ W * gap := (div_le_iff₀ hgap).1 hW
        calc r = 1 * r := (one_mul r).symm
          _ ≤ W * gap * r := mul_le_mul_of_nonneg_right hWgap hr0.le
          _ = W * (gap * r) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hlen (by linarith)
    have hv := one_le_pow₀ (n := k) (g.budget hsm₀)
    have hK₁ : 0 ≤ K₁ := hK.trans hKK
    calc _ ≤ |(p.finish:ℝ)| + |(p.start:ℝ)| := abs_sub _ _
      _ ≤ 2 * K * A r ^ 2 := by linarith
      _ ≤ 2 * K * (W * A T₀ ^ 2) := mul_le_mul_of_nonneg_left hAT (by linarith)
      _ = 2 * K * W * A T₀ ^ 2 := by ring
      _ ≤ K₁ * A T₀ ^ 2 := mul_le_mul_of_nonneg_right hKW (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK₁ hv) (sq_nonneg _)
  have hold := nest false o p a b near hT₀ (by rw [hage]; exact hs0)
    ⟨by rw [hage]; linarith, by rw [hage]; linarith, by rw [hage]; linarith⟩ hstart
  rw [hage, budget_short hr0 hτ hτ1] at hold
  let V := Z * (1 / τ) ^ κ
  have hV : 1 ≤ V := by
    have := g.budget hs0
    rwa [budget_short hr0 hτ hτ1] at this
  obtain ⟨hdisp, hcost⟩ := hold
  -- the new piece
  have dA := abs_le.1 hda
  have dB := abs_le.1 hdb
  have hδr : 4 * (δ * r) ≤ τ * r := by
    calc _ = 4 * δ * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδτ hr0.le
  rw [age_sub] at hage
  have hδA : 2 * (δ * A r ^ 2) ≤ A (τ * r) ^ 2 := by
    calc 2 * (δ * A r ^ 2) ≤ τ * A r ^ 2 := by
          have := mul_le_mul_of_nonneg_right hδτ (sq_nonneg (A r))
          have h0 : 0 ≤ δ * A r ^ 2 := by positivity
          linarith
      _ ≤ τ * (1 / τ * A (τ * r) ^ 2) := mul_le_mul_of_nonneg_left hAA hτ.le
      _ = _ := by field_simp
  have hδA1 : δ * A r ^ 2 ≤ 1 * A r ^ 2 := mul_le_mul_of_nonneg_right hδ1 (sq_nonneg _)
  have hxH : |(x:ℝ)| ≤ (H + 1) * A r ^ 2 := by
    have h1 := hsites a ha
    have h2 := abs_sub_abs_le_abs_sub (x:ℝ) (p.site a)
    rw [abs_sub_comm] at h2
    linarith
  have hyH : |(y:ℝ)| ≤ (H + 1) * A r ^ 2 := by
    have h1 := hsites b hb
    have h2 := abs_sub_abs_le_abs_sub (y:ℝ) (p.site b)
    rw [abs_sub_comm] at h2
    linarith
  have hG : 0 ≤ B₁ * V ^ k + 1 := by positivity
  obtain ⟨q, hq, hq'⟩ := g.connect (s := τ * r) (G := B₁ * V ^ k + 1) (l := (H + 1) / τ)
    (x := x) (y := y) hs0 (hrr.trans g.r_le) ha' hb'
    ⟨by linarith [(abs_le.1 hta').1], by linarith [(abs_le.1 htb').2], by rw [age_sub]; linarith⟩
    (by
      have h1 : τ * r ≤ 2 * ageBetween X a' b' := by rw [age_sub]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hW2 (by linarith)))
    hG (hxH.trans hN) (hyH.trans hN)
    (by
      have h1 : (y:ℝ) - x = ((p.site b:ℝ) - p.site a) + (((p.site a:ℝ) - x) -
        ((p.site b:ℝ) - y)) := by ring
      have h2 := abs_add_le ((p.site b:ℝ) - p.site a) (((p.site a:ℝ) - x) - ((p.site b:ℝ) - y))
      have h3 := abs_sub ((p.site a:ℝ) - x) ((p.site b:ℝ) - y)
      rw [h1, add_mul, one_mul]
      linarith)
    hslow
    (by
      refine (max_le hxH hyH).trans ?_
      calc (H + 1) * A r ^ 2 ≤ (H + 1) * (1 / τ * A (τ * r) ^ 2) :=
            mul_le_mul_of_nonneg_left hAA (by linarith)
        _ = _ := by ring)
    (by rw [age_sub]; linarith)
  rw [budget_short hr0 hτ hτ1] at hq'
  refine ⟨q, hq, ?_⟩
  have hold := (abs_le.1 hcost).1
  have hE : 0 ≤ endCost C W M B₁ H τ V m m₁ k := by
    have h₁ := g.C_one; have h₂ := g.M_one
    have h₃ : 0 ≤ Real.log (3 + (H + 1) / τ) := Real.log_nonneg (by
      have : 0 ≤ (H + 1) / τ := by positivity
      linarith)
    unfold endCost; positivity
  have h1 : endCost C W M B₁ H τ V m m₁ k * A (τ * r) ≤ η * A r := by
    calc _ ≤ endCost C W M B₁ H τ V m m₁ k * (R * τ ^ α₀ * A r) :=
          mul_le_mul_of_nonneg_left (g.shrink hτ hτ1 hs0) hE
      _ = endCost C W M B₁ H τ V m m₁ k * (R * τ ^ α₀) * A r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hA.le
  have h2 : endCost C W M B₁ H τ V m m₁ k * A (τ * r) =
      (2 * C * W * (1 + (B₁ * V ^ k + 1) * W) ^ m + M * (V + Real.log (3 + (H + 1) / τ)) ^ k) *
        A (τ * r) + B₁ * V ^ (k * m₁) * A (τ * r) := by unfold endCost; ring
  simp only [V] at *
  linarith

/-- **The least cost after a move of both ends**, in one direction. -/
lemma compare (hB₁ : 1 ≤ B₁) (hK : 0 ≤ K) (hKK : K ≤ K₁) (hKW : 2 * K * W ≤ K₁)
    (hT : 2 * T ≤ W) (hT0 : 0 ≤ T) (hW : 1 / gap ≤ W) (hgap : 0 < gap)
    (nest : NestedAt X Y A W r s₀ S₁ N κ Z K₁ B₁ m₁ k)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτg : 2 * τ < gap) (hδ : 0 ≤ δ) (hδτ : 4 * δ ≤ τ)
    (hsm : 2 * s₀ ≤ τ * r) (hS : W * r ≤ S₁)
    (hH : H = range M f γ W Z k K (linkCost C W M Z m k K))
    (hN : (H + 1) * A r ^ 2 ≤ N)
    (hslow₀ : B₀ * (2 * K * W * (A r ^ 2 / r)) < qs)
    (hslow : B₀ * ((B₁ * (Z * (1 / τ) ^ κ) ^ k + 1) * W * (A (τ * r) ^ 2 / (τ * r))) < qs)
    (hsmall : endCost C W M B₁ H τ (Z * (1 / τ) ^ κ) m m₁ k * (R * τ ^ α₀) ≤ η / 2)
    {i y i' y' : ℤ} (h₁ : Separated o (r / X.α) (A r ^ 2) T K gap a c i y)
    (h₂ : Separated o (r / X.α) (A r ^ 2) T K gap a' c' i' y')
    (hta : |time a - time a'| ≤ δ * (r / X.α)) (htc : |time c - time c'| ≤ δ * (r / X.α))
    (hi : |(i:ℝ) - i'| ≤ δ * A r ^ 2) (hy : |(y:ℝ) - y'| ≤ δ * A r ^ 2) {μ μ' : ℝ}
    (hμ : LeastCost (Endpoints Y o a c i y) (rawSpeed X) ↑μ)
    (hμ' : LeastCost (Endpoints Y o a' c' i' y') (rawSpeed X) ↑μ') :
    μ' ≤ μ + η * (A r / X.d) := by
  have n := g.near
  have hr := n.r
  have hr0 : 0 < r := by linarith
  have hα := X.pos
  have hU : 0 ≤ linkCost C W M Z m k K := by
    have h₁ := g.C_one; have h₂ := g.M_one; have h₃ := g.W_two; have h₄ := g.Z_one
    have h₅ : 0 ≤ Real.log (3 + K) := Real.log_nonneg (by linarith)
    unfold linkCost; positivity
  have hKH : K ≤ H := by rw [hH]; exact n.range_ge hK hU
  have hKN : K * A r ^ 2 ≤ N :=
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans hN
  have hsg : s₀ ≤ gap * r := by
    have := mul_le_mul_of_nonneg_right hτg.le hr0.le
    nlinarith [g.one_le (le_refl s₀)]
  obtain ⟨z, hz, -, hzl, hzc, -⟩ := g.least hK hT hT0 hgap hW hsg hKN hslow₀ h₁
  obtain ⟨p, ⟨⟨hp, rfl, rfl⟩, rfl, rfl⟩, rfl, hopt⟩ := optimum_of_least hμ
  obtain ⟨q, ⟨⟨_, rfl, rfl⟩, rfl, rfl⟩, rfl, hq⟩ := optimum_of_least hμ'
  have hpc : historyCost X p ≤ linkCost C W M Z m k K * A r := by
    refine le_trans ?_ hzc
    rw [raw_cost, raw_cost]
    exact mul_le_mul_of_nonneg_left (hopt z hz) X.d_pos.le
  obtain ⟨la, lc, ta, tc, hlen, sa, sc⟩ := h₁
  obtain ⟨la', lc', ta', tc', -, sa', sc'⟩ := h₂
  rw [near_time] at ta tc ta' tc'
  have hw := window_of hT hr0.le hT0 ta tc
  have hsites := fun e he => n.sites (e := e) hK hU hp hw (on_first hp)
    (by rw [at_first hp]; exact sa) hpc he
  rw [← hH] at hsites
  have hage : gap * r ≤ ageBetween X p.first p.last := by
    rw [← mul_div_assoc, div_le_iff₀' hα] at hlen
    exact hlen
  have hrα : 0 < r / X.α := by positivity
  have hτr : 0 < τ * (r / X.α) := by positivity
  have hlen2 : 2 * (τ * (r / X.α)) < time p.last - time p.first :=
    lt_of_lt_of_le (by nlinarith) hlen
  obtain ⟨l, hl, hl', el⟩ := layer_interpolate (t := time p.first + τ * (r / X.α)) (on_first hp)
    (on_last hp) hp.2.2.1 (by linarith) (by linarith)
  obtain ⟨u, hu, hu', eu⟩ := layer_interpolate (t := time p.last - τ * (r / X.α)) (on_first hp)
    (on_last hp) hp.2.2.1 (by linarith) (by linarith)
  have hlu : l ≤ u := (earlier (by rw [el, eu]; linarith)).le
  have hτα : X.α * (τ * (r / X.α)) = τ * r := by field_simp
  have al : ageBetween X p.first l = τ * r := by
    unfold ageBetween; rw [el, add_sub_cancel_left, hτα]
  have au : ageBetween X u p.last = τ * r := by
    unfold ageBetween; rw [eu, sub_sub_cancel, hτα]
  have mid : ∀ z, p.On o z → |X.α * time z| ≤ T * r := fun z hz => by
    have e₁ := mul_le_mul_of_nonneg_left (time_mono hz.2.1) hα.le
    have e₂ := mul_le_mul_of_nonneg_left (time_mono hz.2.2) hα.le
    exact abs_le.2 ⟨(abs_le.1 ta).1.trans e₁, e₂.trans (abs_le.1 tc).2⟩
  have hδr : 0 ≤ δ * r := by positivity
  have hδA : 0 ≤ δ * A r ^ 2 := by positivity
  obtain ⟨q₁, e₁, c₁⟩ := g.move hB₁ hK hKK hKW (hK.trans hKH) hT hW hgap nest hτ hτ1 hδ hδτ hsm hS
    hN hslow hsmall hp hopt ta tc hage sa sc hsites (on_first hp) hl hl'.1 al
    ⟨_, on_first hp, le_rfl, hl'.1, by rw [at_first hp]; exact sa⟩ la' hl.1 ta' (mid l hl)
    (time_move X hta) (by simpa using hδr) (x := q.start) (y := p.site l)
    (by rw [at_first hp]; exact hi) (by simpa using hδA)
  obtain ⟨q₂, e₂, c₂⟩ := g.move hB₁ hK hKK hKW (hK.trans hKH) hT hW hgap nest hτ hτ1 hδ hδτ hsm hS
    hN hslow hsmall hp hopt ta tc hage sa sc hsites hu (on_last hp) hu'.2 au
    ⟨_, on_last hp, hu'.2, le_rfl, sc⟩ hu.1 lc' (mid u hu) tc'
    (by simpa using hδr) (time_move X htc) (x := p.site u) (y := q.finish)
    (by simpa using hδA) hy
  obtain ⟨w, hw', eq'⟩ := paste g.cut e₁ (cut_endpoints g.cut hp hl hu hlu) e₂ (rawSpeed X)
  have h3 := hq w hw'
  rw [eq'] at h3
  rw [cost_three g.cut hp hl hu hlu (rawSpeed X)]
  rw [raw_cost, raw_cost] at c₁ c₂
  have hd := X.d_pos
  have d₁ : q₁.cost (rawSpeed X) ≤ (p.restrict p.first l).cost (rawSpeed X) +
      η / 2 * (A r / X.d) := by
    refine le_of_mul_le_mul_left (c₁.trans_eq ?_) hd
    field_simp
  have d₂ : q₂.cost (rawSpeed X) ≤ (p.restrict u p.last).cost (rawSpeed X) +
      η / 2 * (A r / X.d) := by
    refine le_of_mul_le_mul_left (c₂.trans_eq ?_) hd
    field_simp
  linarith

/-- **L:mix-shell-ends**, the connections. -/
lemma connections (hB₁ : 1 ≤ B₁) (hK : 0 ≤ K) (hKK : K ≤ K₁) (hKW : 2 * K * W ≤ K₁)
    (hT : 2 * T ≤ W) (hT0 : 0 ≤ T) (hW : 1 / gap ≤ W) (hgap : 0 < gap)
    (nest : NestedAt X Y A W r s₀ S₁ N κ Z K₁ B₁ m₁ k)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hτg : 2 * τ < gap) (hδ : 0 ≤ δ) (hδτ : 4 * δ ≤ τ)
    (hsm : 2 * s₀ ≤ τ * r) (hS : W * r ≤ S₁)
    (hH : H = range M f γ W Z k K (linkCost C W M Z m k K))
    (hN : (H + 1) * A r ^ 2 ≤ N)
    (hslow₀ : B₀ * (2 * K * W * (A r ^ 2 / r)) < qs)
    (hslow : B₀ * ((B₁ * (Z * (1 / τ) ^ κ) ^ k + 1) * W * (A (τ * r) ^ 2 / (τ * r))) < qs)
    (hsmall : endCost C W M B₁ H τ (Z * (1 / τ) ^ κ) m m₁ k * (R * τ ^ α₀) ≤ η / 2)
    (hL₁ : linkCost C W M Z m k K ≤ L) (hL₂ : lowCost M Z k K * W ^ γ ≤ L) :
    Connections Y o (rawSpeed X) (r / X.α) (A r ^ 2) (A r / X.d) T K gap L δ η := by
  intro a c i y h₁
  have n := g.near
  have hr0 : 0 < r := by linarith [n.r]
  have hA : 0 < A r := by linarith [n.A]
  constructor
  · have hU : 0 ≤ linkCost C W M Z m k K := by
      have h₁ := g.C_one; have h₂ := g.M_one; have h₃ := g.W_two; have h₄ := g.Z_one
      have h₅ : 0 ≤ Real.log (3 + K) := Real.log_nonneg (by linarith)
      unfold linkCost; positivity
    have hKN : K * A r ^ 2 ≤ N := by
      refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans hN
      rw [hH]; linarith [n.range_ge hK hU]
    have hsg : s₀ ≤ gap * r := by
      have := mul_le_mul_of_nonneg_right hτg.le hr0.le
      nlinarith [g.one_le (le_refl s₀)]
    obtain ⟨q, -, -, hq, hup, hlo⟩ := g.least hK hT hT0 hgap hW hsg hKN hslow₀ h₁
    refine ⟨_, hq, ?_⟩
    rw [abs_le, ← mul_div_assoc, ← neg_div, le_cost, cost_le]
    exact ⟨le_trans (neg_le_neg (mul_le_mul_of_nonneg_right hL₂ hA.le)) hlo,
      hup.trans (mul_le_mul_of_nonneg_right hL₁ hA.le)⟩
  · intro _ a' c' i' y' h₂ _ hta htc hi hy μ μ' hμ hμ'
    have e₁ := g.compare hB₁ hK hKK hKW hT hT0 hW hgap nest hτ hτ1 hτg hδ hδτ hsm hS hH hN hslow₀
      hslow hsmall h₁ h₂ hta htc hi hy hμ hμ'
    have e₂ := g.compare hB₁ hK hKK hKW hT hT0 hW hgap nest hτ hτ1 hτg hδ hδτ hsm hS hH hN hslow₀
      hslow hsmall h₂ h₁ (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
      (by rwa [abs_sub_comm]) hμ' hμ
    rw [abs_le]
    constructor <;> linarith

end

end Field

end TetrominoDeposition.Mix.Radii
