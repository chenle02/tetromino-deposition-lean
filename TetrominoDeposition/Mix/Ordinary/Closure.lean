/- Le Chen. **L:mix-a44** from the cost bounds of L:mix-cost. The event is that of E:mix-53 and
does not depend on K. The sizes are polynomials in H = (1 + K) L, where L is the logarithmic
size of the statement, so the constant is a power of 1 + K, with exponents that come before K.
Book, Chapter 19. -/
module

public import TetrominoDeposition.Mix.Ordinary.Control
import TetrominoDeposition.Mix.PathCost.Lines
import TetrominoDeposition.Shells.Intervals.Errors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Mix.Ordinary

open Graphical (Time Counts Marks)
open Ages (Diagram)

universe v

/-- A nonnegative function of the size with polynomial growth. -/
def Tame (F : ℝ → ℝ) : Prop :=
  ∃ (c : ℝ) (k : ℕ), 1 ≤ c ∧ ∀ H : ℝ, 1 ≤ H → 0 ≤ F H ∧ F H ≤ c * H ^ k

namespace Tame
variable {F G : ℝ → ℝ}

lemma const {a : ℝ} (ha : 0 ≤ a) : Tame fun _ => a :=
  ⟨1 + a, 0, by linarith, fun H _ => ⟨ha, by rw [pow_zero]; linarith⟩⟩

lemma size : Tame fun H => H :=
  ⟨1, 1, le_rfl, fun H h => ⟨by linarith, by rw [one_mul, pow_one]⟩⟩

lemma add (hF : Tame F) (hG : Tame G) : Tame fun H => F H + G H := by
  obtain ⟨c, k, hc, hF⟩ := hF
  obtain ⟨d, l, hd, hG⟩ := hG
  refine ⟨c + d, k + l, by linarith, fun H h => ?_⟩
  obtain ⟨h1, h2⟩ := hF H h
  obtain ⟨h3, h4⟩ := hG H h
  refine ⟨by linarith, ?_⟩
  have h5 : H ^ k ≤ H ^ (k + l) := pow_le_pow_right₀ h (Nat.le_add_right _ _)
  have h6 : H ^ l ≤ H ^ (k + l) := pow_le_pow_right₀ h (Nat.le_add_left _ _)
  have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ c by linarith)
  have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ d by linarith)
  linarith

lemma mul (hF : Tame F) (hG : Tame G) : Tame fun H => F H * G H := by
  obtain ⟨c, k, hc, hF⟩ := hF
  obtain ⟨d, l, hd, hG⟩ := hG
  refine ⟨c * d, k + l, one_le_mul_of_one_le_of_one_le hc hd, fun H h => ?_⟩
  obtain ⟨h1, h2⟩ := hF H h
  obtain ⟨h3, h4⟩ := hG H h
  refine ⟨mul_nonneg h1 h3, (mul_le_mul h2 h4 h3 (h1.trans h2)).trans_eq ?_⟩
  rw [pow_add]
  ring

lemma pow (hF : Tame F) (n : ℕ) : Tame fun H => F H ^ n := by
  obtain ⟨c, k, hc, hF⟩ := hF
  refine ⟨c ^ n, k * n, one_le_pow₀ hc, fun H h => ?_⟩
  obtain ⟨h1, h2⟩ := hF H h
  exact ⟨pow_nonneg h1 n, (pow_le_pow_left₀ h1 h2 n).trans_eq (by rw [mul_pow, pow_mul])⟩

end Tame

section Sizes

variable {B₀ C J E : ℝ} (p n : ℕ)

lemma err_tame (hC : 0 ≤ C) (hE : 0 ≤ E) {N : ℝ → ℝ} (hN : Tame N) :
    Tame fun H => err E C p H (N H) :=
  (((Tame.const hE).mul ((Tame.size.add hN).pow p)).add (.const hC)).add (.const zero_le_one)

lemma cost₀_tame (hC : 0 ≤ C) (hE : 0 ≤ E) : Tame (cost₀ C E p n) :=
  (((Tame.const (show 0 ≤ 2 * C by linarith)).mul (((Tame.const zero_le_one).add .size).pow n)).add
    (err_tame p hC hE (.const le_rfl))).add .size

lemma far_tame (hC : 0 ≤ C) {F G : ℝ → ℝ} (hF : Tame F) (hG : Tame G) :
    Tame fun H => 1 + C * (2 * (F H + 2 * G H)) :=
  (Tame.const zero_le_one).add ((Tame.const hC).mul ((Tame.const zero_le_two).mul
    (hF.add ((Tame.const zero_le_two).mul hG))))

lemma far₁_tame (hC : 0 ≤ C) (hE : 0 ≤ E) : Tame (far₁ C E p n) :=
  far_tame hC (cost₀_tame p n hC hE) (err_tame p hC hE (.const le_rfl))

lemma far₂_tame (hC : 0 ≤ C) (hE : 0 ≤ E) : Tame (far₂ C E p n) :=
  far_tame hC (cost₀_tame p n hC hE) (err_tame p hC hE (far₁_tame p n hC hE))

lemma err₂_tame (hC : 0 ≤ C) (hE : 0 ≤ E) : Tame (err₂ C E p n) :=
  (err_tame p hC hE ((far₁_tame p n hC hE).add (far₂_tame p n hC hE))).add .size

lemma step₂_tame (hC : 0 ≤ C) (hJ : 0 ≤ J) (hE : 0 ≤ E) : Tame (step₂ C J E p n) :=
  ((Tame.const (show 0 ≤ 21 * C * J by positivity)).mul (err₂_tame p n hC hE)).add
    ((Tame.const zero_le_two).mul (far₂_tame p n hC hE))

lemma last₂_tame (hB : 0 ≤ B₀) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hE : 0 ≤ E) :
    Tame (last₂ B₀ C J E p n) :=
  (Tame.const zero_le_two).mul ((Tame.const zero_le_one).add ((Tame.const hC).mul
    ((Tame.const zero_le_two).mul (((Tame.const (show 0 ≤ 2 * C by linarith)).mul
      (((Tame.const zero_le_one).add ((Tame.const hB).mul (step₂_tame p n hC hJ hE))).pow n)).add
        ((Tame.const (show (0:ℝ) ≤ 4 by norm_num)).mul (err₂_tame p n hC hE))))))

lemma test₂_tame (hB : 0 ≤ B₀) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hE : 0 ≤ E) :
    Tame (test₂ B₀ C J E p n) :=
  ((Tame.const hB).mul ((((Tame.const hB).mul (step₂_tame p n hC hJ hE)).add .size).add
    (.const zero_le_one))).add (err_tame p hC hE (.const le_rfl))

end Sizes

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ω : S}

lemma PiecesBounded.weaken {A : ℝ → ℝ} {r s L L' : ℝ} {w : Set Time} {x y q : ℤ}
    (h : PiecesBounded X A r s L w x y q ω) (hL : L ≤ L') (hA : ∀ l, s ≤ l → 0 ≤ A l) :
    PiecesBounded X A r s L' w x y q ω := by
  intro a b m h1 h2 h3 h4 i j q₁ q₂ q₃ V₁ V₂ V₃ k₁ k₂ k₃ hq
  obtain ⟨h5, h6⟩ := h a b m h1 h2 h3 h4 i j q₁ q₂ q₃ V₁ V₂ V₃ k₁ k₂ k₃ hq
  exact ⟨fun c hc d hd => (h5 c hc d hd).trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _)),
    h6.trans (mul_le_mul_of_nonneg_right hL (hA _ h2))⟩

lemma Frame.later {A : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {B₀ C Q J t₁ t : ℝ} {m : ℕ}
    (F : Frame A Φ B₀ C Q J t₁ m) (h : t₁ ≤ t) : Frame A Φ B₀ C Q J t m :=
  { B₀_ge := F.B₀_ge
    C_ge := F.C_ge
    J_ge := F.J_ge
    t₁_ge := F.t₁_ge.trans h
    one := fun l hl => F.one l (h.trans hl)
    mono := fun k l hk => F.mono k l (h.trans hk)
    root := fun k l hk => F.root k l (h.trans hk)
    jump := fun l hl => F.jump l (h.trans hl)
    nonneg := F.nonneg
    anti := F.anti
    speed := F.speed
    scaled := F.scaled
    line := F.line
    linear := fun l x hl => F.linear l x (h.trans hl)
    poly := fun l x hl => F.poly l x (h.trans hl) }

/-- The facts of the shape hold from each later age on. -/
lemma Shaped.later {A : ℝ → ℝ} {lam ρ B₀ C J t₁ t c : ℝ} {m N : ℕ}
    (g : Shaped X A lam ρ B₀ C J t₁ c m N) (h : t₁ ≤ t) : Shaped X A lam ρ B₀ C J t c m N :=
  ⟨g.frame.later h, g.speed_le, g.slope, g.zero, g.cut, g.dual,
    fun l P hP hl => g.slow l P hP (h.trans hl)⟩

/-- **L:mix-a44.** -/
theorem ordinarySupply : OrdinarySupply.{v} := by
  intro HS HP HC
  obtain ⟨B₀, C, J, r₀, m, hC, hJ, hr₀, shaped⟩ :=
    shaped_supply HS HP (PathCost.uniformSupportLines HS HP)
  obtain ⟨_, _, s₀, -, -, hs₀, scale⟩ := HS
  obtain ⟨t₀, ht₀, HC⟩ := HC
  -- the accuracy, and the bounds of the costs at it
  have hε : 0 < 1 / (20 * J) := by positivity
  have hε4 : 1 / (20 * J) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  obtain ⟨p, r₁, -, hr₁, HC⟩ := HC _ hε hε4
  set ρ := max r₀ (max r₁ s₀) with hρ
  have hρ0 : r₀ ≤ ρ := le_max_left _ _
  have hρ1 : r₁ ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
  have hρs : s₀ ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Cc, hCc, HC⟩ := HC ρ hρ1
  obtain ⟨t₁, c, M, ht₁, hc, shaped⟩ := shaped ρ hρ0
  obtain ⟨E, r₂, hE, hr₂, paid⟩ := paid_supply HP ht₀ hCc p
  have hC0 : 0 ≤ C := by linarith
  have hJ0 : 0 ≤ J := by linarith
  have hE0 : 0 ≤ E := by linarith
  set B₁ := max B₀ 0 with hB₁
  obtain ⟨a, k, ha, hlast⟩ := last₂_tame (B₀ := B₁) p m (le_max_right _ _) hC0 hJ0 hE0
  obtain ⟨d, l, hd, htest⟩ := test₂_tame (B₀ := B₁) p m (le_max_right _ _) hC0 hJ0 hE0
  set t := max t₁ r₂ with ht
  have htρ : ρ ≤ t := ht₁.trans (le_max_left _ _)
  have ht0 : t₀ ≤ t := hr₂.trans (le_max_right _ _)
  set B := Cc + a + c * d ^ M with hB
  have hcd : 0 ≤ c * d ^ M := by positivity
  have hB1 : 1 ≤ B := by linarith
  refine ⟨t, B, k, l * M, k + l * M, by linarith, hB1, fun K hK S _ X => ?_⟩
  obtain ⟨⟨A', hA'⟩, HC⟩ := HC S X
  refine ⟨⟨A', fun s hs => hA' s (ht0.trans hs)⟩, fun A hA b T u z hb hT hu => ?_⟩
  -- the two scales agree from the age ρ on
  have agree : ∀ s, t ≤ s → A' s = A s := fun s hs =>
    (scale S X s (hρs.trans (htρ.trans hs))).1.unique (hA' s (ht0.trans hs)) (hA s hs)
  obtain ⟨-, ⟨lam, hlam⟩, HC⟩ := HC A' hA'
  obtain ⟨G, -, inG, tail⟩ := HC lam hlam b T u z hb (by linarith) hu
  have sh := shaped S X A' lam (fun s hs => hA' s ((hr₁.trans hρ1).trans hs)) hlam
  have hB₀ := sh.frame.B₀_ge
  have eB : B₁ = B₀ := max_eq_left (by linarith)
  rw [eB] at hlast htest
  have hK1 : 1 ≤ (1 + K) ^ (k + l * M) := one_le_pow₀ (by linarith)
  have hK0 : 0 ≤ B * (1 + K) ^ (k + l * M) := by positivity
  -- the event
  have key : ∀ ω ∈ costsHold X A' t₀ (A' ρ ^ 2 / ρ) lam (1 / (20 * J)) Cc p b T u z,
      ω ∈ ordinaryHold X A t K (B * (1 + K) ^ (k + l * M)) k (l * M) b T u z := by
    intro ω hω D s hD hs L size r f hr hf hl w hw
    have hs1 : 1 ≤ s := by linarith
    have hsT : s ≤ T := by linarith
    have hL : 1 ≤ L := by
      have h1 := Shells.Intervals.log_nonneg (div_nonneg (by linarith : 0 ≤ T)
        (by linarith : 0 ≤ s))
      have h2 := Shells.Intervals.log_nonneg (show 0 ≤ D by linarith)
      change 1 ≤ u + Real.log (2 + T / s) + Real.log (2 + D)
      linarith
    let H := (1 + K) * L
    have hKH : K ≤ H := by change K ≤ (1 + K) * L; nlinarith
    have hLH : L ≤ H := by change L ≤ (1 + K) * L; nlinarith
    have hH : 1 ≤ H := hL.trans hLH
    have g : Sample X ω A' A' t₀ t Cc C E (1 / (20 * J)) (A' ρ ^ 2 / ρ) lam b T u z D s H p :=
      { hold := hω
        paid := fun h l h1 h2 h3 => paid S X A' hA' h l ((le_max_right _ _).trans h1) h2 h3
        agree := fun _ _ => rfl
        one := fun l hl => (hA' l (ht0.trans hl)).1
        t₀_ge := ht₀
        t₁_ge := ht0
        Cc_ge := hCc
        C_ge := hC
        E_ge := hE
        eps := hε
        eps_le := by linarith
        u_ge := hu
        D_ge := hD
        base := hs
        T_ge := hsT
        one' := fun l hl => (hA' l hl).1
        size := hLH
        slope := sh.slope
        nonneg := sh.frame.nonneg
        zero := sh.zero
        cut := sh.cut
        dual := sh.dual }
    have sh' := sh.later (le_max_left t₁ r₂)
    have small : 20 * J * (1 / (20 * J)) ≤ 1 := by
      rw [mul_one_div_cancel (by positivity)]
    have test : c * test₂ B₀ C J E p m H ^ M ≤ s := by
      obtain ⟨h1, h2⟩ := htest H hH
      refine le_trans ?_ size
      calc _ ≤ c * (d * H ^ l) ^ M := by gcongr
        _ = c * d ^ M * (1 + K) ^ (l * M) * L ^ (l * M) := by
          change c * (d * ((1 + K) * L) ^ l) ^ M = _
          rw [mul_pow, ← pow_mul, mul_pow]; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) ?_ (by positivity)
            (by linarith)) (by positivity)
          exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
    obtain ⟨h1, h2⟩ := ordinary_on g sh' small hK hKH test hr (hb.trans hr) hf hl hw
    have e1 := agree T hT
    have e2 := agree (f - r) (hs.trans hl)
    have e3 := agree s hs
    rw [e1, e2] at h1
    refine ⟨h1, fun x y q V hp nb => ?_⟩
    rw [e1, e2, e3] at h2
    have h3 := PiecesBounded.weaken (h2 x y q V hp nb) (L' := B * (1 + K) ^ (k + l * M) * L ^ k)
      (by
        refine (hlast H hH).2.trans ?_
        change a * ((1 + K) * L) ^ k ≤ _
        rw [mul_pow, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) ?_ (by positivity)
          (by linarith)) (by positivity)
        exact pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
      (fun l hl => by linarith [(hA' l (ht0.trans (hs.trans hl))).1])
    intro a' b' m' k1 k2 k3 k4 i j q₁ q₂ q₃ V₁ V₂ V₃ k5 k6 k7 k8
    have h4 := h3 a' b' m' k1 k2 k3 k4 i j q₁ q₂ q₃ V₁ V₂ V₃ k5 k6 k7 k8
    rwa [agree (b' - a') (hs.trans k2)] at h4
  -- its probability
  have sub : (ordinaryHold X A t K (B * (1 + K) ^ (k + l * M)) k (l * M) b T u z)ᶜ ≤ᵐ[X.law]
      {ω | Cell.modSlab (X.N ω) (Cell.marks (X.B ω)) (X.physical b) (X.physical (b + T)) ∉ G} := by
    filter_upwards [inG] with ω h hn hin
    exact hn (key ω (h hin))
  calc _ ≤ X.law.real {ω | Cell.modSlab (X.N ω) (Cell.marks (X.B ω)) (X.physical b)
          (X.physical (b + T)) ∉ G} :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    _ ≤ Cc * Real.exp (-u) := tail
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have : B ≤ B * (1 + K) ^ (k + l * M) := le_mul_of_one_le_right (by linarith) hK1
      linarith

end TetrominoDeposition.Mix.Ordinary
