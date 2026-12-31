/-
Le Chen. The early upper bound on the fourth norm of the spatial mean. Book L:rc-early, Step
2, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.EarlyUpper.Target
public import TetrominoDeposition.Ring.EarlyUpper.Bound
public import TetrominoDeposition.Ring.EarlyUpper.Telescope
public import TetrominoDeposition.Ring.EarlyUpper.Sum
public import TetrominoDeposition.Ring.Restriction.Closure
public import TetrominoDeposition.Ring.ColourMoment.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring

open Graphical Lift Confined

namespace EarlyUpper

lemma mean_const_add_sum {L : ℕ} [NeZero L] (c : ℝ) (s : Finset ℕ) (f : ℕ → ZMod L → ℝ) :
    mean (fun i => c + ∑ k ∈ s, f k i) = c + ∑ k ∈ s, mean (f k) := by
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  simp only [mean]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Finset.sum_comm, add_div, Finset.sum_div]
  congr 1
  field_simp

/-- c plus the first term D₀ − c and the differences D_k − D_{k-1} is D_n. -/
lemma telescope (D : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    c + ∑ k ∈ Finset.range (n + 1), (if k = 0 then D 0 - c else D k - D (k - 1)) = D n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    ring

lemma window_mono {L : ℕ} (x : ZMod L) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : window x r₁ ⊆ window x r₂ :=
  Icc_subset_Icc (Int.ceil_mono (by linarith)) (Int.floor_mono (by linarith))

lemma rOf_mono {b : ℝ} (k : ℕ) : rOf b k ≤ rOf b (k + 1) := by
  unfold rOf
  have : (0:ℝ) ≤ b^2 := sq_nonneg b
  have h2 : ((2^k : ℕ) : ℝ) ≤ ((2^(k+1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
  nlinarith

end EarlyUpper

open EarlyUpper

/-- L:rc-early, Step 2, from the colour bound 5B. -/
theorem earlyUpper_of.{u} (hcm : ColourMoment.{u}) : EarlyUpper.{u} := by
  intro α ha
  obtain ⟨exist, ret⟩ := conditionalReturn.{u} α ha
  obtain ⟨-, rst⟩ := restriction.{u} α ha
  refine ⟨exist, ?_⟩
  intro B t₀ a R A c hr hA hc C p hC hp
  obtain ⟨K4, hK4, ret4⟩ := ret B t₀ a R A c hr hA hc C p 4 hC hp (by norm_num)
  obtain ⟨K5, hK5, rst5⟩ := rst B t₀ a R A c hr hA hc C p hC hp 2 (by norm_num)
  obtain ⟨S, hS, hS1⟩ := grows hr
  refine ⟨S, 12 * (K4 + K5) + 96 * K5, hS, by positivity, ?_⟩
  intro Ω _ P _ N M hm v hpen hjoin L _ hL t u htu s b hSs hw H Y Y₀
  have hs : t₀ ≤ s := hS.trans hSs
  have hb1 : 1 ≤ b := hS1 s hSs
  have hb0 : 0 ≤ b := by linarith
  have hLpos : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have e4 : ENNReal.ofReal 4 = 4 := by norm_num
  have mc : Measurable (fun z : ℤ => (z:ℝ)) := measurable_from_top
  -- the dyadic heights H_{2^k} at every site
  let D : ℕ → ZMod L → Ω → ℝ := fun k i ω =>
    Restriction.height ((word L (N ω) (M ω) u).drop (total (sites L (N ω)) t))
      ((i.val : ℕ) : ℤ) (b^2) (2^k)
  have hsite : ∀ i : ZMod L, ((((i.val : ℕ) : ℤ)) : ZMod L) = i := fun i => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  -- 5F at every site and dyadic j = 2^k, with N = 2
  have F : ∀ (i : ZMod L) (k : ℕ),
      MemLp (fun ω => H ω i - D k i ω) 4 P ∧
      lpNorm (fun ω => H ω i - D k i ω) 4 P ≤ K5 * b * ((((2^k : ℕ) : ℝ))^2)⁻¹ ∧
      (rOf b k < (L:ℝ)/4 → ∃ φ : (Cell.Observation → ℕ) → ℤ, Measurable φ ∧
        ∀ᵐ ω ∂P, D k i ω = (φ (localData (window i (rOf b k)) t u (rep L) (N ω) (M ω)) : ℝ)) := by
    intro i k
    obtain ⟨-, -, hmem, hnorm, hread⟩ := rst5 Ω P N M hm hpen hjoin L hL t u htu hs hw
      ((i.val : ℕ) : ℤ) (2^k) Nat.one_le_two_pow
    have hfun : (fun ω => H ω i - D k i ω) = fun ω =>
        run ((word L (N ω) (M ω) u).drop (total (sites L (N ω)) t)) 0 ((((i.val : ℕ) : ℤ)) : ZMod L)
          - Restriction.height ((word L (N ω) (M ω) u).drop (total (sites L (N ω)) t))
            ((i.val : ℕ) : ℤ) (b^2) (2^k) := by
      funext ω; rw [hsite]
    rw [hfun]
    rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two] at hnorm
    refine ⟨hmem, hnorm, fun hlt => ?_⟩
    obtain ⟨φ, hφ, he⟩ := hread hlt
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [regular_ae hm.1] with ω hω
    have hnot : ¬ ((L:ℝ)/4 ≤ ((2^k : ℕ) : ℝ) * b^2) := not_le.mpr hlt
    simp only [D, Restriction.height, hnot, ↓reduceIte]
    rw [he _ _ hω]
    rfl
  -- at q = 4 at every site
  have Rt : ∀ i : ZMod L, MemLp (fun ω => H ω i - v*s) 4 P ∧
      lpNorm (fun ω => H ω i - v*s) 4 P ≤ K4 * b := by
    intro i
    obtain ⟨-, -, -, hX, hY, hXY⟩ := ret4 Ω P N M hm hpen hjoin L hL t u htu hs hw ((i.val : ℕ) : ℤ)
    rw [e4] at hX hY hXY
    have hfun : (fun ω => H ω i - v*s) = fun ω =>
        run ((word L (N ω) (M ω) u).drop (total (sites L (N ω)) t)) 0
          ((((i.val : ℕ) : ℤ)) : ZMod L) - v*s := by
      funext ω; rw [hsite]
    rw [hfun]
    exact ⟨hY, le_trans (le_add_of_nonneg_left ENNReal.toReal_nonneg) hXY⟩
  -- the last dyadic scale: from 2^n₀ W ≥ L/4 on the height is the full height
  have hex : ∃ n : ℕ, (L:ℝ)/4 ≤ ((2^n : ℕ) : ℝ) * b^2 := by
    refine ⟨L, ?_⟩
    have h1 : (L:ℝ) ≤ ((2^L : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : 1 ≤ b^2 := by nlinarith
    nlinarith
  classical
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, (L:ℝ)/4 ≤ ((2^n₀ : ℕ) : ℝ) * b^2 := ⟨Nat.find hex, Nat.find_spec hex⟩
  -- the terms: the first term and the dyadic differences
  let Z : ℕ → ZMod L → Ω → ℝ := fun k i ω =>
    if k = 0 then D 0 i ω - v*s else D k i ω - D (k - 1) i ω
  have hY : ∀ ω, Y ω = v*s + ∑ k ∈ Finset.range (n₀ + 1), mean (fun i => Z k i ω) := by
    intro ω
    have hH : ∀ i, H ω i = v*s + ∑ k ∈ Finset.range (n₀ + 1), Z k i ω := by
      intro i
      have tel := telescope (fun k => D k i ω) (v*s) n₀
      show H ω i = v*s + ∑ k ∈ Finset.range (n₀ + 1),
        (if k = 0 then D 0 i ω - v*s else D k i ω - D (k - 1) i ω)
      rw [tel]
      simp only [D, Restriction.height, hn₀, ↓reduceIte, hsite]
      rfl
    show mean (H ω) = _
    rw [show H ω = fun i => v*s + ∑ k ∈ Finset.range (n₀ + 1), Z k i ω from funext hH]
    exact mean_const_add_sum (v*s) _ (fun k i => Z k i ω)
  have hZ : ∀ k i, MemLp (Z k i) 4 P ∧ lpNorm (Z k i) 4 P ≤ hOf K4 K5 b k := by
    intro k i
    rcases k with _ | k
    · have hfun : Z 0 i = fun ω => (H ω i - v*s) - (H ω i - D 0 i ω) := by
        funext ω; simp only [Z, ↓reduceIte]; ring
      rw [hfun]
      refine ⟨(Rt i).1.sub (F i 0).1, ?_⟩
      calc lpNorm (fun ω => (H ω i - v*s) - (H ω i - D 0 i ω)) 4 P
          ≤ lpNorm (fun ω => H ω i - v*s) 4 P + lpNorm (fun ω => H ω i - D 0 i ω) 4 P :=
            lpNorm_sub_le (Rt i).1 (by norm_num)
        _ ≤ K4 * b + K5 * b * ((((2^0 : ℕ) : ℝ))^2)⁻¹ := add_le_add (Rt i).2 (F i 0).2.1
        _ = hOf K4 K5 b 0 := by simp only [hOf, ↓reduceIte]; norm_num; ring
    · have hfun : Z (k+1) i = fun ω => (H ω i - D k i ω) - (H ω i - D (k+1) i ω) := by
        funext ω; simp only [Z, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring
      rw [hfun]
      refine ⟨(F i k).1.sub (F i (k+1)).1, ?_⟩
      have hp : (0:ℝ) < ((2^k : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos k
      have e1 : ((2^(k+1) : ℕ) : ℝ) = 2 * ((2^k : ℕ) : ℝ) := by push_cast; ring
      have hinv : ((((2^(k+1) : ℕ) : ℝ))^2)⁻¹ ≤ ((((2^k : ℕ) : ℝ))^2)⁻¹ := by
        rw [e1]; exact inv_anti₀ (by positivity) (by nlinarith)
      have hKb : 0 ≤ K5 * b := by positivity
      calc lpNorm (fun ω => (H ω i - D k i ω) - (H ω i - D (k+1) i ω)) 4 P
          ≤ lpNorm (fun ω => H ω i - D k i ω) 4 P + lpNorm (fun ω => H ω i - D (k+1) i ω) 4 P :=
            lpNorm_sub_le (F i k).1 (by norm_num)
        _ ≤ K5 * b * ((((2^k : ℕ) : ℝ))^2)⁻¹ + K5 * b * ((((2^(k+1) : ℕ) : ℝ))^2)⁻¹ :=
            add_le_add (F i k).2.1 (F i (k+1)).2.1
        _ ≤ 2 * K5 * b * ((((2^k : ℕ) : ℝ))^2)⁻¹ := by
            nlinarith [mul_le_mul_of_nonneg_left hinv hKb]
        _ = hOf K4 K5 b (k+1) := by
            simp only [hOf, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  -- each term through 5B, in its branch of the colouring
  have hT : ∀ k ∈ Finset.range (n₀ + 1),
      MemLp (fun ω => mean (fun i => Z k i ω) - ∫ ξ, mean (fun i => Z k i ξ) ∂P) 4 P ∧
      lpNorm (fun ω => mean (fun i => Z k i ω) - ∫ ξ, mean (fun i => Z k i ξ) ∂P) 4 P ≤
        12 * hOf K4 K5 b k * Real.sqrt (rOf b k) / Real.sqrt L := by
    intro k _
    refine term_bound hcm hm t u (Z k) (fun i => (hZ k i).1) (fun i => (hZ k i).2)
      (rOf_one_le hb1 k) ?_
    by_cases hcov : (L:ℝ) ≤ 4 * rOf b k
    · exact Or.inl hcov
    right
    have hlt : rOf b k < (L:ℝ)/4 := by linarith
    rcases k with _ | k
    · choose φ hφ hφe using fun i => (F i 0).2.2 hlt
      refine ⟨fun i x => (φ i x : ℝ) - v*s, fun i => (mc.comp (hφ i)).sub_const _, fun i => ?_⟩
      filter_upwards [hφe i] with ω hω
      simp only [Z, ↓reduceIte, hω]
    · have hlt0 : rOf b k < (L:ℝ)/4 := (rOf_mono k).trans_lt hlt
      choose φ₂ hφ₂ hφ₂e using fun i => (F i (k+1)).2.2 hlt
      choose φ₁ hφ₁ hφ₁e using fun i => (F i k).2.2 hlt0
      refine ⟨fun i x => (φ₂ i x : ℝ) - (φ₁ i (mask (window i (rOf b k)) x) : ℝ),
        fun i => (mc.comp (hφ₂ i)).sub (mc.comp ((hφ₁ i).comp (mask_meas _))), fun i => ?_⟩
      filter_upwards [hφ₂e i, hφ₁e i] with ω h2 h1
      have hmask := localData_mask (window_mono i (rOf_mono (b := b) k)) t u (rep L) (N ω) (M ω)
      simp only [Z, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h2, h1, hmask]
  -- the sum
  have hsum := centred_sum (n₀ + 1) Z (fun k i => (hZ k i).1) Y (v*s) hY
  show MemLp (fun ω => Y ω - ∫ ξ, Y ξ ∂P) 4 P ∧
    lpNorm (fun ω => Y ω - ∫ ξ, Y ξ ∂P) 4 P ≤ (12 * (K4 + K5) + 96 * K5) * b^2 / Real.sqrt L
  rw [hsum]
  refine ⟨memLp_finsetSum' _ fun k hk => (hT k hk).1, ?_⟩
  calc lpNorm (∑ k ∈ Finset.range (n₀ + 1),
        fun ω => mean (fun i => Z k i ω) - ∫ ξ, mean (fun i => Z k i ξ) ∂P) 4 P
      ≤ ∑ k ∈ Finset.range (n₀ + 1),
          lpNorm (fun ω => mean (fun i => Z k i ω) - ∫ ξ, mean (fun i => Z k i ξ) ∂P) 4 P :=
        lpNorm_sum_le (fun k hk => (hT k hk).1) (by norm_num)
    _ ≤ ∑ k ∈ Finset.range (n₀ + 1), 12 * hOf K4 K5 b k * Real.sqrt (rOf b k) / Real.sqrt L :=
        Finset.sum_le_sum fun k hk => (hT k hk).2
    _ ≤ (12 * (K4 + K5) + 96 * K5) * b^2 / Real.sqrt L := sum_le hK5.le hb1 hLpos n₀

/-- L:rc-early, Step 2. -/
theorem earlyUpper.{u} : EarlyUpper.{u} := earlyUpper_of colourMoment

end TetrominoDeposition.Ring
