/-
Le Chen. Taking the subdivision first and the ring width second. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Balance.Target
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace TetrominoDeposition.Ring.Balance

lemma subdivisions {a R : ℝ} (ha : 0 < a) (hR : 1 ≤ R) (X : ℝ) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → X^2 ≤ (d : ℝ)^a / R := by
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨d₀, hd⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (X^2 * R)))
  exact ⟨max 1 d₀, le_max_left _ _, fun d h =>
    (le_div_iff₀ (zero_lt_one.trans_le hR)).mpr (hd d (le_trans (le_max_right _ _) h))⟩

/-- Beyond this width all matching times work, without choosing an inverse. -/
lemma width_cutoff {B : ℝ → ℝ} {t₀ a R : ℝ} (hf : Box.firstRatios B t₀ a R)
    (H : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ L₀ : ℕ, 32 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, t₀ ≤ T → (B T)^2 = (L : ℝ) →
      t₀ ≤ T / d ∧ H ≤ T / d := by
  let s := max t₀ H * d
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨n, hn⟩ := exists_nat_gt ((B s)^2)
  refine ⟨max 32 n, le_max_left _ _, ?_⟩
  intro L hL T ht he
  have hs : s ≤ T := by
    by_contra! h
    have hv := hf.2.2.2.2.1 (show T ∈ Set.Ici t₀ from ht)
      (show s ∈ Set.Ici t₀ from ht.trans h.le) h.le
    have hh := pow_le_pow_left₀ (hf.2.2.2.1 _ ht).le hv 2
    rw [he] at hh
    exact (not_lt_of_ge (Nat.cast_le.mpr ((le_max_right _ _).trans hL) : (n:ℝ) ≤ L))
      (hh.trans_lt hn)
  exact max_le_iff.mp ((le_div_iff₀ (zero_lt_one.trans_le hd')).mpr hs)

lemma match_scale {B : ℝ → ℝ} {t₀ a b R T : ℝ} {d L : ℕ}
    (hf : Box.firstRatios B t₀ a R)
    (hb : ∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b)
    (hd : 1 ≤ d) (ht : t₀ ≤ T) (hm : (B T)^2 = (L : ℝ)) (hh : t₀ ≤ T / d) :
    let A := Real.sqrt (L : ℝ)
    let w := B (T / d)
    let ρ := A / w
    B T = A ∧ 1 ≤ ρ ∧ (d : ℝ)^a / R ≤ ρ ∧ ρ ≤ R * (d : ℝ)^b ∧
      ρ^2 ≤ (d : ℝ) ∧ (L : ℝ) / w^2 = ρ^2 := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd'
  have ht0 := zero_lt_one.trans_le (hf.1.trans ht)
  have hs := div_le_self ht0.le hd'
  have hρ := hf.2.2.2.2.2 (T / d) T hh hs
  have hu := hb (T / d) T hh hs
  have he : T / (T / d) = (d : ℝ) := by field_simp
  rw [he] at hρ hu
  have hA : B T = Real.sqrt L := by rw [← hm, Real.sqrt_sq (hf.2.2.2.1 _ ht).le]
  have hw := hf.2.2.2.1 _ hh
  have hl : 1 ≤ B T / B (T / d) := (one_le_div hw).mpr (hf.2.2.2.2.1 hh ht hs)
  dsimp only
  rw [← hA]
  refine ⟨rfl, hl, hρ.1, hu, ?_, ?_⟩
  · exact (pow_le_pow_left₀ (zero_le_one.trans hl) hρ.2 2).trans_eq (Real.sq_sqrt hd0.le)
  · rw [div_pow, hm]

end TetrominoDeposition.Ring.Balance
