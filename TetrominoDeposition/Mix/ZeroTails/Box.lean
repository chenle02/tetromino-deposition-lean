/-
Le Chen. Proof of `ZeroTails`, step 6: the largest centred score over a box of outputs. On a further
window of length of order L every site of the box is reached from one output, and the noise on the
way is of order L. So one output carries the whole box, with constants that do not depend on L/D(T).
-/
module

public import TetrominoDeposition.Mix.ZeroTails.Reach
public import TetrominoDeposition.Mix.ZeroTails.Moments
public import TetrominoDeposition.Mix.ZeroTails.Scale
import TetrominoDeposition.Mix.RedrawClosure
import TetrominoDeposition.Mix.BridgePaths
import TetrominoDeposition.Mix.ScorePath
import TetrominoDeposition.Cell.ConnectionBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.ZeroTails

open Graphical ZeroRays ZeroScore
open TetrominoDeposition.Cell (allSticky)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {g : ℝ → ℝ} {b ν θ : ℝ}

/-! ### Facts on one affine piece -/

/-- The centred score at the slope b+θ, on an affine piece of slope ν. -/
def centred (g : ℝ → ℝ) (b ν θ : ℝ) (n : Counts) (w : Noise) (y : ℤ) (t : Time) : ℝ :=
  straight n w (b + θ) y 0 t - t * (g b + ν * θ)

/-- What is used of the function g and of the scale. -/
structure Facts (g : ℝ → ℝ) (P : Measure Ω) (N : Ω → Counts) (W : Ω → Noise) (b ν η B : ℝ) :
    Prop where
  clocks : BrownianClocks P N W
  pos : 0 < η
  small : η ≤ 1
  growth : Growth B (scoreMean g P N W b)
  size : ∀ T : ℝ, 1 ≤ T → ∀ t : Time, t ≤ T → ∀ θ, |θ| ≤ η → ∀ y,
    ∫ ω, |centred g b ν θ (N ω) (W ω) y t| ∂P ≤ 12 * scale g P N W b T

theorem facts {η l r : ℝ} (h : BrownianClocks P N W) (hg : IsSpeed 0 g)
    (hp : Piece g l r b ν η) : ∃ B, Facts g P N W b ν η B := by
  obtain ⟨C,hC,bound⟩ := size_bound |b| (abs_nonneg b)
  obtain ⟨K,hK,root⟩ := root_log
  have grow : Growth (C * K) (scoreMean g P N W b) := by
    intro s hs
    refine ⟨integral_nonneg fun ω => abs_nonneg _,fun σ hσ hsσ => ?_⟩
    have := bound Ω P N W h g hg b le_rfl 0 s.toNNReal σ hσ (by rwa [Real.coe_toNNReal s hs])
    rw [Real.coe_toNNReal s hs] at this
    refine this.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (root σ hσ) hC.le
  refine ⟨C * K,h,hp.pos,hp.small,grow,fun T hT t ht θ hθ y => ?_⟩
  obtain ⟨lo,hi⟩ := abs_le.mp hθ
  have e₁ : g (b + θ) = g b + ν * θ := by
    rw [hp.line (b + θ) ⟨by linarith [hp.left],by linarith [hp.right]⟩]; ring
  have e₂ : g (b - θ) = g b - ν * θ := by
    rw [hp.line (b - θ) ⟨by linarith [hp.left],by linarith [hp.right]⟩]; ring
  have near := near_size h hg e₁ e₂ y t
  rw [e₁] at near
  have sc := scale_ge grow hT t.2 ht
  have em : scoreMean g P N W b t = ∫ ω, |straight (N ω) (W ω) b 0 0 t - t * g b| ∂P := by
    simp [scoreMean]
  rw [NNReal.val_eq_coe, em] at sc
  refine near.trans ?_
  change _ ≤ 12 * Speed.horizonScale (scoreMean g P N W b) T
  linarith

variable {η B : ℝ}

omit [IsProbabilityMeasure P] in
lemma Facts.scale_pos (F : Facts g P N W b ν η B) {T : ℝ} (hT : 1 ≤ T) :
    1 ≤ scale g P N W b T := scale_one F.growth hT

/-- Markov's inequality for the centred score. -/
lemma Facts.markov (F : Facts g P N W b ν η B) {T : ℝ} (hT : 1 ≤ T) {t : Time} (ht : t ≤ T)
    (hθ : |θ| ≤ η) (y : ℤ) {c : ℝ} (hc : 0 < c) :
    P {ω | c ≤ |centred g b ν θ (N ω) (W ω) y t|} ≤
      ENNReal.ofReal (12 * scale g P N W b T / c) := by
  have i : Integrable (fun ω => |centred g b ν θ (N ω) (W ω) y t|) P :=
    abs_int (straight_int F.clocks _ _ _) _
  have := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => abs_nonneg _) i c).trans
    (F.size T hT t ht θ hθ y)
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hc]; linarith)

/-! ### Paths to every site of a box -/

lemma all_sticky (h : Clocks P N) :
    MarkedClocks 1 P N (fun _ => allSticky) := by
  refine ⟨h,measurable_const,indepFun_const_right _ _,?_,fun j => ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S A _
    by_cases hA : ∀ i ∈ S, true ∈ A i
    · rw [Finset.prod_congr rfl fun i hi => show P ((fun _ => allSticky i) ⁻¹' A i) = 1 by
        rw [show (fun _ : Ω => allSticky i) ⁻¹' A i = univ from
          preimage_const_of_mem (hA i hi), measure_univ], Finset.prod_const_one]
      rw [show (⋂ i ∈ S, (fun _ : Ω => allSticky i) ⁻¹' A i) = univ from
        eq_univ_of_forall fun ω => mem_iInter₂.mpr hA, measure_univ]
    · push Not at hA
      obtain ⟨i,hi,hA⟩ := hA
      have hz : (fun _ : Ω => allSticky i) ⁻¹' A i = ∅ := preimage_const_of_notMem hA
      rw [Finset.prod_eq_zero hi (by rw [hz, measure_empty])]
      exact measure_mono_null (biInter_subset_of_mem hi) (by rw [hz, measure_empty])
  · rw [bernoulliMeasure_one]
    exact hasLaw_dirac_iff.mpr (ae_of_all _ fun _ => rfl)

/-- The same word is a path for every noise. -/
lemma other_noise {n : Counts} {w w' : Noise} {r : ℝ} {a t : Time} {e : Bool} {y x : ℤ}
    {l : List ℤ} {q : ℝ} (h : NoiseRoute r n w a e t y l x q) :
    ∃ q', NoiseRoute r n w' a e t y l x q' := by
  induction h with
  | stop no => exact ⟨_,.stop no⟩
  | step hu hit last hc _ ih =>
    obtain ⟨q',h⟩ := ih
    exact ⟨_,.step hu hit last hc h⟩

lemma hop_passage {n : Counts} (hn : regular n) (w : Noise) {a t : Time} (hat : a ≤ t) {y x : ℤ}
    (h : ¬ Cell.passage n (Cell.marks allSticky) a t x y < 0) : ∃ q, Hop n w a t y x q := by
  have ne : (Cell.weightsAt n (Cell.marks allSticky) a t x y).Nonempty := by
    by_contra hn
    refine h ?_
    rw [Cell.passage, ite_eq_right hn]
    exact WithBot.bot_lt_coe 0
  obtain ⟨q,cs,hr⟩ := ne
  obtain ⟨c,hc⟩ := Bridge.to_noise (d := 0) (κ := 0) hn hr true t rfl hat (by simp)
  rw [stream_sticky] at hc
  obtain ⟨q',h'⟩ := other_noise (w' := w) hc
  exact ⟨q',c,h'⟩

/-- **The box bound.** The constants C₀ and C₁ do not contain M. -/
theorem box_bound (F : Facts g P N W b ν η B) : ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ M : ℝ, 1 ≤ M →
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T → ∀ t : Time, t ≤ T → ∀ m θ : ℝ, |θ| ≤ η →
      let L := M * scale g P N W b T
      P {ω | ∃ y : ℤ, m ≤ y ∧ y ≤ m + L ∧ C₀ * L ≤ centred g b ν θ (N ω) (W ω) y t} ≤
        ENNReal.ofReal (C₁ / M) := by
  have hc := all_sticky F.clocks.1
  obtain ⟨d,hd,conn⟩ := Cell.connection_bound (Cell.cell_inputs hc) (Cell.cell_interacts (by simp))
  obtain ⟨κ,hκ⟩ := exists_nat_gt (3 / d)
  have hκ0 : 0 < (κ : ℝ) := lt_trans (by positivity) hκ
  have hκ1 : 1 ≤ (κ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hκ0)
  have hκd : 3 ≤ d * κ := by rw [div_lt_iff₀ hd] at hκ; linarith
  set Q := 20 + |g b| + |ν| with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨1 + 2 * (|b| + 1) + 2 * κ * Q,29,by positivity,by norm_num,fun M hM => ?_⟩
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
      calc 2 * κ * L = 2 * κ * M * scale g P N W b T := by simp only [L]; ring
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
  -- the three bad events
  let E₁ : Set Ω := ⋃ y ∈ J, {ω | Cell.passage (N ω) (Cell.marks allSticky) t (t + k) y o < 0}
  let E₂ : Set Ω := {ω | ¬ ∀ x ∈ ({o} : Finset ℤ), ∀ s ∈ Icc t t', ∀ a ∈ Icc t s,
    ∀ (e : Bool) (c : List ℤ) (y : ℤ) (q : ℝ), NoiseRoute 0 (N ω) (W ω) a e s x c y q →
      (c.length : ℝ) ≤ 30 * k ∧ |(y : ℝ) - x| ≤ 30 * k ∧ |q| ≤ 20 * k}
  let E₃ : Set Ω := {ω | L ≤ |centred g b ν θ (N ω) (W ω) o t'|}
  have exp_small : (L + 1) * Real.exp (-L) ≤ 2 / L := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by linarith)]
    nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ L by linarith)]
  have p₁ : P.real E₁ ≤ 2 / M := by
    calc _ ≤ ∑ y ∈ J, P.real {ω | Cell.passage (N ω) (Cell.marks allSticky) t (t + k) y o < 0} :=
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
  have p₂ : P.real E₂ ≤ 3 / M := by
    have := redrawBound Ω P N W (mix F.clocks).toStickyNoise k t t' {o} (hL.trans hkL) htt
      (by rw [ht']; push_cast; linarith [show (0 : ℝ) ≤ k from by positivity])
    refine this.trans ?_
    rw [Finset.card_singleton]
    have e : Real.exp (-3 * k) ≤ 1 / M := by
      rw [show (-3 * (k : ℝ)) = -(3 * k) by ring, Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by linarith) ?_
      linarith [Real.add_one_le_exp (3 * (k : ℝ))]
    calc _ ≤ 3 * ((1 : ℕ) : ℝ) * (1 / M) := by gcongr
      _ = _ := by push_cast; ring
  have p₃ : P E₃ ≤ ENNReal.ofReal (24 / M) := by
    refine (F.markov (by linarith : (1 : ℝ) ≤ 2 * T) hs hθ o (by linarith : 0 < L)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := scale_double F.growth hT1
    change 12 * Speed.horizonScale _ (2 * T) * M ≤ 24 * (M * Speed.horizonScale _ T)
    nlinarith
  have cover : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ y : ℤ, m ≤ y ∧ y ≤ m + L ∧ (1 + 2 * (|b| + 1) + 2 * κ * Q) * L ≤
      centred g b ν θ (N ω) (W ω) y t} → ω ∈ E₁ ∪ E₂ ∪ E₃ := by
    filter_upwards [paths_good F.clocks] with ω hω
    rintro ⟨y,hy₁,hy₂,hy⟩
    by_contra bad
    simp only [mem_union, not_or] at bad
    obtain ⟨⟨b₁,b₂⟩,b₃⟩ := bad
    have hyJ := mJ.mpr ⟨hy₁,hy₂⟩
    obtain ⟨q,hq⟩ := hop_passage hω.1.1 (W ω) htt fun h => b₁ (mem_iUnion₂.mpr ⟨y,hyJ,h⟩)
    obtain ⟨c,hq'⟩ := hq
    have hq20 := (not_not.mp b₂ o (Finset.mem_singleton_self o) t' ⟨htt,le_rfl⟩ t ⟨le_rfl,htt⟩
      true c y q hq').2.2
    obtain ⟨p,hp,e⟩ := (straight_greatest hω.1 (W ω) (b + θ) y 0 t).1
    have j := (hop_mem.mpr ⟨p,hp,rfl,rfl⟩ : Hop (N ω) (W ω) 0 t y p.2.1 p.2.2)
    obtain ⟨p',hp',e₁,e₂⟩ := hop_mem.mp (Hop.join ⟨c,hq'⟩ j bot_le htt)
    have top := (straight_greatest hω.1 (W ω) (b + θ) o 0 t').2 (mem_image_of_mem _ hp')
    dsimp only at e top
    rw [e₁, e₂] at top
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
    have s₄ := neg_abs_le q
    have s₅ := neg_abs_le ((b + θ) * ((y : ℝ) - o))
    simp only [centred] at hy ⊢
    have ct : (t' : ℝ) = t + k := by rw [ht']; push_cast; ring
    rw [ct]
    have ex : (b + θ) * ((p.2.1 : ℝ) - o) =
        (b + θ) * ((p.2.1 : ℝ) - y) + (b + θ) * ((y : ℝ) - o) := by ring
    rw [hQ] at s₃ hy
    nlinarith
  calc _ ≤ P (E₁ ∪ E₂ ∪ E₃) := measure_mono_ae cover
    _ ≤ P E₁ + P E₂ + P E₃ := (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ ENNReal.ofReal (2 / M) + ENNReal.ofReal (3 / M) + ENNReal.ofReal (24 / M) := by
      gcongr
      · rw [← ofReal_measureReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal p₁
      · rw [← ofReal_measureReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal p₂
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring

end TetrominoDeposition.Mix.ZeroTails
