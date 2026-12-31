/-
Le Chen. Proof of L:mix-cost: all bounds of one window. For long
durations the slow and the steep paths are two cases. For short durations the paths are short
and the dual cost is a part of the error. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Costs.SlowProb
public import TetrominoDeposition.Mix.Costs.Near
import TetrominoDeposition.Mix.Ordinary.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Costs

open Ages (Diagram)
open Shells.Dual (phi)
open Bins (Slopes gainOf growth)
open Ordinary (kappa_nn)

/-- The bounds of one window [s, s + 3 H] for the durations between H and 2 H, or up to 2 when
H = 1, and for the paths with one end within R of z. -/
def Box {S : Type*} [MeasurableSpace S] (X : Diagram S) (s H R z qs lam ε q E : ℝ) (ω : S) :
    Prop :=
  ∀ (r f : ℝ) (x y : ℤ), s ≤ r → r < f → f ≤ s + 3 * H → f - r ≤ 2 * H → (H ≤ f - r ∨ H = 1) →
    (|(x:ℝ) - z| ≤ R ∨ |(y:ℝ) - z| ≤ R) →
      CostsAtLeast X r f x y
        ((1 - ε) * ((f - r) * cutDual X qs lam (((x:ℝ) - y) / (f - r))) - E) ω ∧
      (|(x:ℝ) - y| ≤ qs * (f - r) → q ≤ f - r →
        Connects X r f x y ((1 + ε) * ((f - r) * phi X.speed (((x:ℝ) - y) / (f - r))) + E) ω)

section OneDiagram

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {ρ A P₀ lam : ℝ}

/-- The cut dual cost is at most linear. -/
lemma cut_linear (h : Slopes X ρ A 8 P₀) (hρ : 1 ≤ ρ) (hAρ : A ≤ ρ)
    (hl : lam * (A ^ 2 / ρ) - (X.speed lam - X.speed 0) = phi X.speed (A ^ 2 / ρ)) {d t : ℝ}
    (ht : 0 < t) : t * cutDual X (A ^ 2 / ρ) lam (d / t) ≤ 2 * P₀ * (t + |d|) := by
  have hA0 := h.A_pos
  have hρ0 := h.r_pos
  have hP : 1 ≤ P₀ := h.P_ge
  have hA2 : 0 < A ^ 2 := by positivity
  have hAA : A ≤ A ^ 2 := by nlinarith [h.A_ge]
  unfold cutDual
  split_ifs with c
  · let x := d / t * ρ / A ^ 2
    have ex : d / t = x * A ^ 2 / ρ := by simp only [x]; field_simp
    have hx : |x| ≤ 1 := by
      simp only [x]
      rw [abs_div, abs_mul, abs_of_pos hρ0, abs_of_pos hA2, div_le_one hA2]
      exact (le_div_iff₀ hρ0).1 c
    have h1 := (unit_cost h (x := x) (by linarith)).2
    rw [← ex] at h1
    have h2 : ρ * phi X.speed (d / t) ≤ P₀ * ρ := by
      calc _ ≤ P₀ * |x| * A := h1
        _ ≤ P₀ * 1 * ρ := by gcongr
        _ = _ := by ring
    have h3 : phi X.speed (d / t) ≤ P₀ := by
      rw [mul_comm P₀] at h2
      exact le_of_mul_le_mul_left h2 hρ0
    have h4 := mul_le_mul_of_nonneg_left h3 ht.le
    have h5 : 0 ≤ P₀ * |d| := by positivity
    have h6 : 0 ≤ P₀ * t := by positivity
    linarith
  · have hΔ : 0 ≤ X.speed lam - X.speed 0 := kappa_nn X lam
    have b₂ := unit_cost h (x := 2) (by norm_num)
    have b₁ := (unit_cost h (x := 1) (by norm_num)).1
    have tw := le_csSup (h.bdd (x := 2) (by norm_num)) ⟨lam, rfl⟩
    have e2 : (2:ℝ) * A ^ 2 / ρ = 2 * (A ^ 2 / ρ) := by ring
    rw [one_mul, ← hl] at b₁
    have hlam : lam ≤ 2 * P₀ := by
      have s1 : lam * (2 * (A ^ 2 / ρ)) - (X.speed lam - X.speed 0) ≤
          phi X.speed (2 * A ^ 2 / ρ) := by rw [e2]; rw [e2] at tw; exact tw
      have s2 := mul_le_mul_of_nonneg_left s1 hρ0.le
      rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at b₂
      have s3 : ρ * (lam * (2 * (A ^ 2 / ρ)) - (X.speed lam - X.speed 0)) =
          ρ * (lam * (A ^ 2 / ρ) - (X.speed lam - X.speed 0)) + lam * A ^ 2 := by field_simp; ring
      have s4 : lam * A ^ 2 ≤ 2 * P₀ * A ^ 2 := by
        have : P₀ * 2 * A ≤ 2 * P₀ * A ^ 2 := by nlinarith
        linarith [b₂.2]
      exact le_of_mul_le_mul_right s4 hA2
    have e : t * (lam * |d / t| - (X.speed lam - X.speed 0)) =
        lam * |d| - t * (X.speed lam - X.speed 0) := by
      rw [abs_div, abs_of_pos ht]; field_simp
    rw [e]
    have h1 := mul_le_mul_of_nonneg_right hlam (abs_nonneg d)
    have h2 := mul_nonneg ht.le hΔ
    have h3 : 0 ≤ 2 * P₀ * t := by positivity
    linarith

/-- Short durations: the dual cost is a part of the error. -/
lemma box_short (h : Slopes X ρ A 8 P₀) (hρ : 1 ≤ ρ) (hAρ : A ≤ ρ)
    (hl : lam * (A ^ 2 / ρ) - (X.speed lam - X.speed 0) = phi X.speed (A ^ 2 / ρ))
    {s H r z R ε q E : ℝ} {ω : S} (hε : 0 < ε) (hε1 : ε < 1) (hR : 1 ≤ R) (hHR : 2 * H ≤ R)
    (hq : 2 * H < q) (hE : (51 + 62 * P₀) * R ≤ E) (hn : Near X s (3 * H) z r R ω) :
    Box X s H r z (A ^ 2 / ρ) lam ε q E ω := by
  intro r f x y hr hrf hf h2 _ hend
  have hP : 1 ≤ P₀ := h.P_ge
  have h0 : 0 < f - r := by linarith
  refine ⟨fun w hw k V hp => ?_, fun _ hq' => by linarith⟩
  obtain ⟨d₁, d₂⟩ := hn r f w x y k V hr hrf.le hf hw hp hend
  refine le_trans ?_ d₂
  have cl := cut_linear h hρ hAρ hl (d := (x:ℝ) - y) h0
  set c := (f - r) * cutDual X (A ^ 2 / ρ) lam (((x:ℝ) - y) / (f - r)) with hc
  have c1 : c ≤ 62 * P₀ * R := by
    refine cl.trans ?_
    calc 2 * P₀ * (f - r + |(x:ℝ) - y|) ≤ 2 * P₀ * (R + 30 * R) := by
          gcongr
          linarith
      _ = _ := by ring
  have c2 : (1 - ε) * c ≤ 62 * P₀ * R := by
    have : 0 ≤ 62 * P₀ * R := by positivity
    rcases le_total 0 c with k | k
    · exact (mul_le_of_le_one_left k (by linarith)).trans c1
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) k).trans this
  linarith

/-- Long durations: the slow and the steep paths. -/
lemma box_long {s H W z qs lam ε q E E₁ : ℝ} {ω : S} (hH : 1 < H) (hE : E₁ ≤ E) (hE0 : 0 ≤ E)
    (hWH : W ≤ H * qs) (g₁ : Slow X s H W z qs ε E₁ ω)
    (g₂ : ∀ (r f : ℝ) (x y : ℤ), InWindow s H (H * qs) z r f x y → qs * (f - r) ≤ |(x:ℝ) - y| →
      CostsAtLeast X r f x y ((1 - ε) *
        ((f - r) * (lam * |((x:ℝ) - y) / (f - r)| - (X.speed lam - X.speed 0)))) ω) :
    Box X s H W z qs lam ε q E ω := by
  intro r f x y hr hrf hf h2 h1 hend
  have h1' : H ≤ f - r := h1.resolve_right hH.ne'
  have h0 : 0 < f - r := by linarith
  have key : |((x:ℝ) - y) / (f - r)| ≤ qs ↔ |(x:ℝ) - y| ≤ qs * (f - r) := by
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
  constructor
  · by_cases c : |(x:ℝ) - y| ≤ qs * (f - r)
    · refine costs_mono (g₁ r f x y ⟨hr, by linarith, h1', h2, hend⟩ c).1 ?_
      rw [cutDual, ite_eq_left (key.2 c)]
      linarith
    · refine costs_mono (g₂ r f x y ⟨hr, by linarith, h1', h2, hend.imp (fun k => k.trans hWH)
        fun k => k.trans hWH⟩ (not_le.1 c).le) ?_
      rw [cutDual, ite_eq_right fun k => c (key.1 k)]
      linarith
  · intro c _
    exact Bins.connects_mono (g₁ r f x y ⟨hr, by linarith, h1', h2, hend⟩ c).2 (by linarith)

end OneDiagram

/-- The bounds of one window hold up to an exponentially small probability. -/
theorem box_prob (HS : UniformScale.{v}) (HP : UniformPowerRatio.{v}) (HJ : UniformJoins.{v})
    (HB : UniformBins.{v}) (HU : FewUpper.{v}) (HL : FewLower.{v}) (HT : SteepBound.{v}) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ (p : ℕ) (r₀ : ℝ), 1 ≤ p ∧ 1 ≤ r₀ ∧ ∀ rs t₀ : ℝ, r₀ ≤ rs → 1 ≤ t₀ → t₀ ≤ rs →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ) (lam : ℝ),
        ScaleFrom X t₀ A →
          let qs := A rs ^ 2 / rs
          (∀ a, t₀ ≤ a → A a ≤ Real.sqrt a) →
          lam * qs - (X.speed lam - X.speed 0) = phi X.speed qs →
            ∀ s H z w : ℝ, 1 ≤ w → 1 ≤ H → H ≤ s →
              X.law.real {ω | ¬ Box X s H (A (max H t₀) ^ 2) z qs lam ε (C * w ^ p)
                (C * w ^ p * A (max H t₀)) ω} ≤ C * Real.exp (-w) := by
  obtain ⟨p₁, r₁, C₁, hp₁, hr₁, hC₁, slow⟩ := slow_prob HS HP HJ HB HU HL hε (by linarith)
  obtain ⟨p₂, r₂, hr₂, steep⟩ := HT ε hε hε1
  obtain ⟨P₀, r₃, hP₀, hr₃, hG⟩ := growth HS HP (Q := 8) (by norm_num)
  obtain ⟨_, _, _, t₁, -, -, -, -, ht₁, hR⟩ := HP
  refine ⟨p₁ + p₂, max (max r₁ r₂) (max r₃ t₁), by omega, hr₁.trans ((le_max_left _ _).trans
    (le_max_left _ _)), fun rs t₀ hrs ht₀ htr => ?_⟩
  have a₁ : r₁ ≤ rs := (le_max_left _ _).trans ((le_max_left _ _).trans hrs)
  have a₂ : r₂ ≤ rs := (le_max_right _ _).trans ((le_max_left _ _).trans hrs)
  have a₃ : r₃ ≤ rs := (le_max_left _ _).trans ((le_max_right _ _).trans hrs)
  have a₄ : t₁ ≤ rs := (le_max_right _ _).trans ((le_max_right _ _).trans hrs)
  have rs1 : 1 ≤ rs := hr₁.trans a₁
  obtain ⟨C₂, hC₂, steep⟩ := steep rs a₂
  let K := rs + C₁ + C₂
  have hK : 1 ≤ K := by simp only [K]; linarith
  obtain ⟨C, hC, c₁, c₂, c₃, c₄, c₅⟩ : ∃ C : ℝ, 1 ≤ C ∧ (51 + 62 * P₀) * (4 * K) ≤ C ∧
      738 ≤ C ∧ 2 * K ≤ C ∧ C₁ ≤ C ∧ C₁ + C₂ ≤ C := by
    have : 0 ≤ (51 + 62 * P₀) * (4 * K) := by positivity
    exact ⟨(51 + 62 * P₀) * (4 * K) + (C₁ + C₂ + 738 + 2 * K), by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨C, hC, fun S _ X A lam hA hAs hl s H z w hw hH hs => ?_⟩
  have := X.prob
  have hw0 : 0 < w := by linarith
  have w₁ : 1 ≤ w ^ (p₁ + p₂) := one_le_pow₀ hw
  have w₂ : w ^ p₁ ≤ w ^ (p₁ + p₂) := pow_le_pow_right₀ hw (by omega)
  have w₃ : w ^ p₂ ≤ w ^ (p₁ + p₂) := pow_le_pow_right₀ hw (by omega)
  have w₄ : w ≤ w ^ (p₁ + p₂) := le_self_pow₀ hw (by omega)
  have w0 : 0 < w ^ (p₁ + p₂) := by linarith
  set B := A (max H t₀) with hBdef
  have hBs : IsScale X (max H t₀) B := hA _ (le_max_right _ _)
  have hB1 : 1 ≤ B := hBs.1
  have e0 : 0 < Real.exp (-w) := Real.exp_pos _
  have sl := hG S X rs (A rs) a₃ (hA rs htr)
  have hKw : K ≤ K * w ^ (p₁ + p₂) := le_mul_of_one_le_right (by linarith) w₁
  rcases lt_or_ge H (K * w ^ (p₁ + p₂)) with short | long
  · -- short durations
    let R := 4 * (K * w ^ (p₁ + p₂))
    have hKR : 2 * K ≤ R := by simp only [R]; linarith
    have hrK : rs ≤ K := by simp only [K]; linarith
    have hR1 : 1 ≤ R := by linarith
    have hBR : B ^ 2 ≤ R := by
      have h1 : B ^ 2 ≤ max H t₀ := by
        calc B ^ 2 ≤ Real.sqrt (max H t₀) ^ 2 := by gcongr; exact hAs _ (le_max_right _ _)
          _ = _ := Real.sq_sqrt (by positivity)
      exact h1.trans (max_le (by simp only [R]; linarith) (by linarith))
    have near := near_prob X (s := s) (L := 3 * H) (z := z) (by linarith) (by linarith) hR1
      (sq_nonneg B) hBR (by simp only [R]; linarith)
    have hwR : w ≤ R := by
      have : w ^ (p₁ + p₂) ≤ K * w ^ (p₁ + p₂) := le_mul_of_one_le_left w0.le hK
      simp only [R]; linarith
    have hAr : A rs ≤ rs := (hAs rs htr).trans (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)
    have cE : (51 + 62 * P₀) * R ≤ C * w ^ (p₁ + p₂) * B := by
      calc (51 + 62 * P₀) * R = (51 + 62 * P₀) * (4 * K) * w ^ (p₁ + p₂) * 1 := by
            simp only [R]; ring
        _ ≤ C * w ^ (p₁ + p₂) * B := by gcongr
    have cq : 2 * H < C * w ^ (p₁ + p₂) := by
      have : 2 * K * w ^ (p₁ + p₂) ≤ C * w ^ (p₁ + p₂) := by gcongr
      linarith
    refine (measureReal_mono (s₂ := {ω | ¬ Near X s (3 * H) z (B ^ 2) R ω}) ?_).trans
      (near.trans ?_)
    · intro ω hω hn
      exact hω (box_short sl rs1 hAr hl hε (by linarith) hR1 (by simp only [R]; linarith) cq cE hn)
    · have : Real.exp (-R) ≤ Real.exp (-w) := Real.exp_le_exp.2 (by linarith)
      gcongr
  · -- long durations
    have hrH : rs ≤ H := by
      have : rs ≤ K := by simp only [K]; linarith
      linarith
    have eB : max H t₀ = H := max_eq_left (htr.trans hrH)
    have eBH : B = A H := by rw [hBdef, eB]
    rw [eB] at hBs
    have k₁ : C₁ * w ^ p₁ ≤ H := le_trans (by
      calc C₁ * w ^ p₁ ≤ K * w ^ (p₁ + p₂) := by gcongr; simp only [K]; linarith) long
    have k₂ : C₂ * w ^ p₂ ≤ H := le_trans (by
      calc C₂ * w ^ p₂ ≤ K * w ^ (p₁ + p₂) := by gcongr; simp only [K]; linarith) long
    have P₁ := slow S X A rs s H z w a₁ (fun a ha => hA a (htr.trans ha)) hw hrH k₁ hs
    have P₂ := steep S X (A rs) lam (hA rs htr) hl s H z w hw k₂ hs
    have wide : A H ^ 2 ≤ H * (A rs ^ 2 / rs) := by
      have hA0 := sl.A_pos
      have h1 := (hR S X rs H (A rs) (A H) a₄ hrH (hA rs htr) (hA H (htr.trans hrH))).2.2
      rw [div_le_iff₀ hA0] at h1
      have hAH := (hA H (htr.trans hrH)).1
      calc A H ^ 2 ≤ (Real.sqrt (H / rs) * A rs) ^ 2 := by gcongr
        _ = H * (A rs ^ 2 / rs) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have err : C₁ * w ^ p₁ * A H ≤ C * w ^ (p₁ + p₂) * A H := by
      have hAH := (hA H (htr.trans hrH)).1
      gcongr
    have hH1 : 1 < H := by
      have : 2 ≤ K := by simp only [K]; linarith
      linarith
    have hE0 : 0 ≤ C * w ^ (p₁ + p₂) * A H := by
      have hAH := (hA H (htr.trans hrH)).1
      positivity
    rw [eBH]
    refine (measureReal_mono (s₂ := _ ∪ _) ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add P₁ P₂).trans ?_))
    · intro ω hω
      by_contra hno
      rw [mem_union, not_or] at hno
      exact hω (box_long hH1 err hE0 wide (not_not.1 hno.1) (not_not.1 hno.2))
    · rw [← add_mul]
      gcongr

end TetrominoDeposition.Mix.Costs
