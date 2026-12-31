/- Le Chen. I2, L:sh-i2. Adapted from Sh/Rays/Tails/Box for move reward 3/4. -/
module

public import TetrominoDeposition.Sh.UprightEquilibrium.Rays.Tails.Facts
public import TetrominoDeposition.Cell.ConnectionBound

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Equilibrium.Rays.Tail

open Graphical Cell

open Mix.ZeroTails (growth_nonneg scale_le scale_double)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {g : ℝ → ℝ} {b ν η B : ℝ}

lemma hop_passage {n : Counts} {a t : Time} {y x : ℤ}
    (h : ¬ Cell.passage n (Cell.marks full) a t x y < 0) : ∃ q, Hop n a t y x q := by
  have ne : (Cell.weightsAt n (Cell.marks full) a t x y).Nonempty := by
    by_contra hn
    refine h ?_
    rw [Cell.passage, ite_eq_right hn]
    exact WithBot.bot_lt_coe 0
  obtain ⟨q,cs,hr⟩ := ne
  exact ⟨_,cs,⟨q,hr⟩,rfl⟩

/-- **The box bound.** The constants C₀ and C₁ do not contain M. -/
theorem box_bound (F : Facts g P N b ν η B) : ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ M : ℝ, 1 ≤ M →
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T → ∀ t : Time, t ≤ T → ∀ m θ : ℝ, |θ| ≤ η →
      let L := M * scale P N b T
      P {ω | ∃ y : ℤ, m ≤ y ∧ y ≤ m + L ∧ C₀ * L ≤ centred g b ν θ (N ω) y t} ≤
        ENNReal.ofReal (C₁ / M) := by
  have hc := Anchor.full_marked F.clocks
  obtain ⟨d,hd,conn⟩ := Cell.connection_bound (Cell.cell_inputs hc) (Cell.cell_interacts (by simp))
  obtain ⟨κ,hκ⟩ := exists_nat_gt (3 / d)
  have hκ0 : 0 < (κ : ℝ) := lt_trans (by positivity) hκ
  have hκ1 : 1 ≤ (κ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hκ0)
  have hκd : 3 ≤ d * κ := by rw [div_lt_iff₀ hd] at hκ; linarith
  set Q := |g b| + |ν| with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨1 + 2 * (|b| + 1) + 2 * κ * Q,26,by positivity,by norm_num,fun M hM => ?_⟩
  have hB := growth_nonneg F.growth
  -- the further window is short
  obtain ⟨T₀,hT₀⟩ : ∃ T₀ : ℝ, ∀ T, T₀ ≤ T →
      2 * κ * M * ((1 + B) * T ^ ((5 : ℝ) / 8)) ≤ T := by
    have k := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 8 by norm_num)).eventually_ge_atTop
      (2 * κ * M * (1 + B))
    obtain ⟨T₀,h⟩ := eventually_atTop.mp k
    refine ⟨max T₀ 1,fun T hT => ?_⟩
    have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hT)
    calc _ = 2 * κ * M * (1 + B) * T ^ ((5 : ℝ) / 8) := by ring
      _ ≤ T ^ ((3 : ℝ) / 8) * T ^ ((5 : ℝ) / 8) := by
        gcongr; exact h T ((le_max_left _ _).trans hT)
      _ = T := by rw [← Real.rpow_add hT0]; norm_num
  refine ⟨max T₀ 1,le_max_right _ _,fun T hT t ht m θ hθ => ?_⟩
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hT
  intro L
  have hD := F.scale_pos hT1
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hM hD
  have hML : M ≤ L := le_mul_of_one_le_right (by linarith) hD
  set k : ℕ := κ * ⌈L⌉₊ with hk
  have kl : κ * L ≤ k := by rw [hk]; push_cast; gcongr; exact Nat.le_ceil _
  have ku : (k : ℝ) ≤ 2 * κ * L := by
    rw [hk]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
    nlinarith
  have hkL : L ≤ k := by nlinarith
  set t' : Time := t + k with ht'
  have htt : t ≤ t' := le_self_add
  have hs : (t' : ℝ) ≤ 2 * T := by
    have a := hT₀ T ((le_max_left _ _).trans hT)
    have c : 2 * κ * L ≤ 2 * κ * M * ((1 + B) * T ^ ((5 : ℝ) / 8)) := by
      have := scale_le F.growth hT1
      calc 2 * κ * L = 2 * κ * M * scale P N b T := by simp only [L]; ring
        _ ≤ _ := by gcongr; exact this
    rw [ht']; push_cast; linarith
  set o : ℤ := ⌊m⌋ with ho
  set J : Finset ℤ := (Finset.Icc ⌈m⌉ ⌊m + L⌋) with hJ
  have mJ {y : ℤ} : y ∈ J ↔ m ≤ y ∧ (y : ℝ) ≤ m + L := by
    rw [hJ, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  have near {y : ℤ} (hy : y ∈ J) : |(y : ℝ) - o| ≤ 2 * L := by
    obtain ⟨h₁,h₂⟩ := mJ.mp hy
    have h₃ := Int.floor_le m
    have h₄ := Int.lt_floor_add_one m
    rw [abs_le]; constructor <;> linarith
  have card : (J.card : ℝ) ≤ L + 1 := by
    rw [hJ, Int.card_Icc]
    have h₁ := Int.floor_le (m + L)
    have h₂ := Int.le_ceil m
    have : ((⌊m + L⌋ + 1 - ⌈m⌉ : ℤ) : ℝ) ≤ L + 1 := by push_cast; linarith
    rcases le_total 0 (⌊m + L⌋ + 1 - ⌈m⌉) with h | h
    · rw [← Int.toNat_of_nonneg h] at this
      exact_mod_cast this
    · rw [Int.toNat_of_nonpos h]; push_cast; linarith
  -- the two bad events
  let E₁ : Set Ω := ⋃ y ∈ J, {ω | Cell.passage (N ω) (Cell.marks full) t (t + k) y o < 0}
  let E₃ : Set Ω := {ω | L ≤ |centred g b ν θ (N ω) o t'|}
  have exp_small : (L + 1) * Real.exp (-L) ≤ 2 / L := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by linarith)]
    nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ L by linarith)]
  have p₁ : P.real E₁ ≤ 2 / M := by
    calc _ ≤ ∑ y ∈ J, P.real {ω | Cell.passage (N ω) (Cell.marks full) t (t + k) y o < 0} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ y ∈ J, Real.exp (-L) := by
        refine Finset.sum_le_sum fun y hy => (conn t k y o).trans (Real.exp_le_exp.mpr ?_)
        have := near hy
        push_cast
        nlinarith
      _ = J.card * Real.exp (-L) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L + 1) * Real.exp (-L) := by gcongr
      _ ≤ 2 / L := exp_small
      _ ≤ 2 / M := by gcongr
  have p₃ : P E₃ ≤ ENNReal.ofReal (24 / M) := by
    refine (F.markov (by linarith : (1 : ℝ) ≤ 2 * T) hs hθ o (by linarith : 0 < L)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := scale_double F.growth hT1
    change 12 * Speed.horizonScale _ (2 * T) * M ≤ 24 * (M * Speed.horizonScale _ T)
    nlinarith
  have cover : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ y : ℤ, m ≤ y ∧ y ≤ m + L ∧ (1 + 2 * (|b| + 1) + 2 * κ * Q) * L ≤
      centred g b ν θ (N ω) y t} → ω ∈ E₁ ∪ E₃ := by
    filter_upwards [search_event F.clocks] with ω hω
    rintro ⟨y,hy₁,hy₂,hy⟩
    by_contra bad
    simp only [mem_union, not_or] at bad
    obtain ⟨b₁,b₃⟩ := bad
    have hyJ := mJ.mpr ⟨hy₁,hy₂⟩
    obtain ⟨q,hq⟩ := hop_passage (t := t + k) fun h => b₁ (mem_iUnion₂.mpr ⟨y,hyJ,h⟩)
    obtain ⟨x,v,j,e⟩ := (score_greatest hω.1 t (b + θ) y).1
    have top := (score_greatest hω.1 t' (b + θ) o).2 ⟨x,_,hq.join j bot_le htt,rfl⟩
    refine b₃ (show L ≤ _ from le_trans ?_ (le_abs_self _))
    have n₁ := near hyJ
    have s₁ : |(b + θ) * ((y : ℝ) - o)| ≤ (|b| + 1) * (2 * L) := by
      rw [abs_mul]
      refine mul_le_mul ((abs_add_le _ _).trans ?_) n₁ (abs_nonneg _) (by positivity)
      linarith [F.small]
    have s₂ : k * (g b + ν * θ) ≤ k * (|g b| + |ν|) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : ν * θ ≤ |ν| * 1 := (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hθ.trans F.small) (abs_nonneg _))
      linarith [le_abs_self (g b)]
    have s₃ : k * Q ≤ 2 * κ * L * Q := by gcongr
    have s₄ := hq.nonneg
    have s₅ := neg_abs_le ((b + θ) * ((y : ℝ) - o))
    simp only [centred] at hy ⊢
    have ct : (t' : ℝ) = t + k := by rw [ht']; push_cast; ring
    rw [ct]
    have ex : (b + θ) * ((x : ℝ) - o) =
        (b + θ) * ((x : ℝ) - y) + (b + θ) * ((y : ℝ) - o) := by ring
    rw [hQ] at s₃ hy
    nlinarith
  calc _ ≤ P (E₁ ∪ E₃) := measure_mono_ae cover
    _ ≤ P E₁ + P E₃ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 / M) + ENNReal.ofReal (24 / M) := by
      gcongr
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal p₁
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring

end TetrominoDeposition.Sh.Upright.Equilibrium.Rays.Tail
