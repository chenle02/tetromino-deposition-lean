/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6f, Chapter 20. One local return event and both
exclusions, on one common scale. Adapted from Cell.PowerReturnClosure.
-/
module

public import TetrominoDeposition.Sh.UprightRate.ReturnPairs
public import TetrominoDeposition.Sh.UprightRate.DisjointProof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell
open Shells CuttingPlanarity BarTest
open Anchor (pre post axis Span span_pre used step_info)
open Function
open scoped Classical

namespace Return

variable {I : ℝ → ℝ}

open Cell.SpatialTest
open Cell.Return (loss rate_above ends_le_loss)

/-- Make all choices before the tested clock space. -/
theorem return_exists (h₀ : UprightGrowth.{u}) (hI : BarRate.{u} I) {b : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1/2)
    (hd : I (2*b) ≤ 8 * I b) {m n w : ℕ} (hm : 1 ≤ m) (hE : loss (4*barDepth I) m ≤ m)
    (hE' : loss (4*barDepth I) m ≤ 0.04 * I b * m)
    (hn : 4000 * (barDepth I : ℝ) ≤ b * n) (hw : 8*(barDepth I*m)+8 ≤ w)
    (s₀ : Time) (i : ℤ) : let ℓ : Time := ((n*(2*m) : ℕ) : Time)
    ∃ F₁ : Set ClockField, IsLocal (box (s₀ + ℓ) ℓ i w) F₁ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        Real.exp (-(1.1 * ℓ * I b)) ≤ P.real {ω | fieldOf (N ω) full ∈ F₁} ∧
        ∀ᵐ ω ∂P, fieldOf (N ω) full ∈ F₁ → returns (N ω) s₀ ℓ i w
          ((Growth.speed P N 0 + b) * ℓ) := by
  intro ℓ
  obtain ⟨S,_,Q,_,N₀,_,g⟩ := bits_exist.{u} 1
  obtain ⟨K,hK⟩ : ∃ K, K = barDepth I := ⟨_,rfl⟩
  obtain ⟨s,-,hsum,hprod⟩ := blocks_chosen hI g.1 hb hb1 hm hE hn
  rw [← hK] at hE' hprod hw
  let σ : ℕ → ℕ := fun j => if h : j < n then s ⟨j,h⟩ else 0
  have hσ : ∀ j : Fin n, σ j = s j := fun j => by simp [σ]
  choose ξ hξ hend using fun j => end_exists g.1 K m (σ j)
  have hℓ : (ℓ:ℝ) = 2 * (n * m) := by
    change (((n*(2*m):ℕ):Time):ℝ) = _
    push_cast; ring
  refine ⟨slabTest s₀ m i (K*m) σ ξ n,slabTest_local (fun j _ => hξ j) hw,
    fun Ω _ P _ N h => ⟨?_,?_⟩⟩
  · rw [slab_chance h, Finset.prod_pow]
    obtain ⟨E,hEd⟩ : ∃ E, E = loss (4*K) m := ⟨_,rfl⟩
    rw [← hEd] at hE'
    rw [← hEd] at hprod
    obtain ⟨Z,hZ⟩ : ∃ Z, Z = ∏ j : Fin n, chance P N (m:Time) (ξ j) (σ j) (K*m) := ⟨_,rfl⟩
    have one : ∏ j, scoreProb Q N₀ K m (s j) ≤ Real.exp (n*E) * Z := by
      have e : Real.exp (n*E) * Z =
          ∏ j : Fin n, Real.exp E * chance P N (m:Time) (ξ j) (σ j) (K*m) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_natCast_mul, hZ]
      rw [e]
      refine Finset.prod_le_prod₀ (fun j _ => scoreProb_nonneg _ _ _) fun j _ => ?_
      rw [← hσ j, chance_same h g.1]
      refine (hend j).trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
      rw [hEd]
      refine le_trans ?_ (ends_le_loss (4*K) m)
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (Nat.cast_nonneg (α := ℝ) m)]
    have low : Real.exp (-(n * (m * I (1.002*b) + 2*E))) ≤ Z := by
      have a := mul_le_mul_of_nonneg_left (hprod.trans one) (Real.exp_pos (-(n*E))).le
      rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at a
      refine (le_of_eq ?_).trans a
      congr 1; ring
    rw [← hZ]
    have sqr := pow_le_pow_left₀ (Real.exp_pos _).le low 2
    refine le_trans ?_ sqr
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have r := rate_above hI.2.2.2.1 hI.2.2.1 hb hd
    have r' := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) m)
    have hI0 : 0 ≤ I b := by
      have := hI.2.2.1 (mem_Ici.2 le_rfl) (mem_Ici.2 hb.le) hb.le
      rwa [hI.2.1] at this
    have hmI : 0 ≤ (m:ℝ) * I b := mul_nonneg (Nat.cast_nonneg m) hI0
    have inner : (m:ℝ) * I (1.002*b) + 2*E ≤ 1.1 * (m * I b) := by linarith
    have outer := mul_le_mul_of_nonneg_left inner (Nat.cast_nonneg (α := ℝ) n)
    rw [hℓ]
    push_cast
    linarith
  · filter_upwards [search_event h, search_event (reflect_inputs (AnchorTest.marked h)).1]
      with ω h₁ h₂ hF
    obtain ⟨p,hp,hx,hy,hc,hv⟩ := slab_returns h₁.1 h₂.1 hF (fun j _ => hξ j) hw
    refine ⟨p,hp,hx,hy,hc,le_trans ?_ hv⟩
    obtain ⟨V,hV,_⟩ := h₀.2.1
    have eq : Growth.speed P N 0 = Growth.speed Q N₀ 0 :=
      ((hV.2.2.2 Ω P N h).1 0).trans ((hV.2.2.2 S Q N₀ g.1).1 0).symm
    rw [eq,hℓ]
    have e : (∑ j ∈ Finset.range n, 2*((σ j:ℝ)/4)) = 2 * ∑ j, (s j : ℝ)/4 := by
      rw [Finset.sum_range,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hσ j]
    rw [e]
    linarith

end Return

open Cell.Return (loss_small loss)
open Return (barDepth)

/-- Q6f, including both path exclusions. -/
theorem returnFromRate (h₀ : UprightGrowth.{u}) {I : ℝ → ℝ} (hI : BarRate.{u} I) :
    BarReturn.{u} I := by
  obtain ⟨_,c,_,_,_,hc,_,hlow⟩ := hI.2.2.2.2.1
  obtain ⟨C₁,hC₁,excl⟩ := BK.sq_exclusions h₀.2.1 hI
  obtain ⟨K,hK⟩ : ∃ K, K = barDepth I := ⟨_,rfl⟩
  have hK1 : (1:ℝ) ≤ K := by rw [hK]; exact_mod_cast (Nat.succ_pos _ : 0 < Return.barDepth I)
  obtain ⟨C₂,hC₂,small⟩ := loss_small (4*K) (ε := min (0.04*c) 1) (lt_min (by positivity) one_pos)
  have hKC : 1 ≤ (K:ℝ) * C₂ := one_le_mul_of_one_le_of_one_le hK1 hC₂
  have hC₂K : C₂ ≤ K * C₂ := le_mul_of_one_le_left (by linarith) hK1
  refine ⟨5,C₁ + 20000*(K*C₂) + 8,by norm_num,by linarith,fun b hb hb2 hd => ?_⟩
  have hb1 : b ≤ 1 := by linarith
  -- the two powers
  obtain ⟨X,hX⟩ : ∃ X, X = b^(-(4:ℝ)) := ⟨_,rfl⟩
  obtain ⟨Y,hY⟩ : ∃ Y, Y = b^(-(5:ℝ)) := ⟨_,rfl⟩
  have hX1 : 1 ≤ X := by
    rw [hX]; exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by norm_num)
  have hYX : Y * b = X := by
    rw [hX, hY, ← Real.rpow_add_one hb.ne']; norm_num
  have hY0 : 0 < Y := by rw [hY]; positivity
  have hXY : X ≤ Y := by rw [← hYX]; exact mul_le_of_le_one_right hY0.le hb1
  have hY1 : 1 ≤ Y := hX1.trans hXY
  rw [← hY]
  -- the block
  obtain ⟨m,hm⟩ : ∃ m, m = ⌈C₂*X⌉₊ := ⟨_,rfl⟩
  have hCX : 1 ≤ C₂*X := one_le_mul_of_one_le_of_one_le hC₂ hX1
  have hmlo : C₂*X ≤ m := hm ▸ Nat.le_ceil _
  have hmhi : (m:ℝ) ≤ 2*(C₂*X) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ C₂*X by linarith)
    rw [← hm] at this; linarith
  obtain ⟨hm1,hloss⟩ := small b hb hb1 m (by rw [← hX]; exact hmlo)
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hb20 : 0 ≤ b^2 := sq_nonneg b
  have hE : loss (4*K) m ≤ m := by
    refine hloss.trans ?_
    have a : min (0.04*c) 1 * b^2 ≤ 1 :=
      (mul_le_of_le_one_left hb20 (min_le_right _ _)).trans (pow_le_one₀ hb.le hb1)
    exact mul_le_of_le_one_left hm0 a
  have hE' : loss (4*K) m ≤ 0.04 * I b * m := by
    refine hloss.trans (mul_le_mul_of_nonneg_right ?_ hm0)
    have a := mul_le_mul_of_nonneg_right (min_le_left (0.04*c) 1) hb20
    have := (hlow b hb hb1).1
    linarith
  have hKX : (K:ℝ)*C₂*X ≤ K*C₂*Y := mul_le_mul_of_nonneg_left hXY (by linarith)
  have hKY : 0 ≤ (K:ℝ)*C₂*Y := by positivity
  have hCY : 0 ≤ C₁*Y := by positivity
  have hKm : (K:ℝ)*m ≤ 2*(K*C₂*X) := by
    calc (K:ℝ)*m ≤ K*(2*(C₂*X)) := mul_le_mul_of_nonneg_left hmhi (by linarith)
      _ = 2*(K*C₂*X) := by ring
  have hwC : ((8*(K*m)+8 : ℕ) : ℝ) ≤ (C₁ + 20000*(K*C₂) + 8) * Y := by push_cast; linarith
  have hlC : ((2*m : ℕ) : ℝ) ≤ (C₁ + 20000*(K*C₂) + 8) * Y := by
    have a : C₂*X ≤ K*C₂*X := mul_le_mul_of_nonneg_right hC₂K (by linarith)
    push_cast; linarith
  refine ⟨8*(K*m)+8,2*m,by omega,by omega,hwC,hlC,fun n hn s₀ i => ?_⟩
  -- the number of pairs
  have hbn : 4000*(K:ℝ) ≤ b*n := by
    have a : 20000*(K*C₂)*Y ≤ n*(2*m) := by
      have : ((n*(2*m) : ℕ) : ℝ) = n*(2*m) := by push_cast; ring
      rw [this] at hn
      linarith
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have a' : 20000*(K*C₂)*Y ≤ n*(4*(C₂*X)) :=
      a.trans (mul_le_mul_of_nonneg_left (by linarith) n0)
    have e : n*(4*(C₂*X)) = (4*C₂*Y)*(b*n) := by rw [← hYX]; ring
    have p : 0 < 4*C₂*Y := by positivity
    have q : (4*C₂*Y)*(5000*K) ≤ (4*C₂*Y)*(b*n) := by rw [← e]; linarith
    have := le_of_mul_le_mul_left q p
    linarith
  subst hK
  obtain ⟨F₁,hloc,hF⟩ := Gain.Return.return_exists h₀ hI hb hb2 hd hm1 hE hE' hbn le_rfl s₀ i
  refine ⟨F₁,hloc,fun Ω _ P _ N h => ?_⟩
  obtain ⟨p₁,p₂⟩ := hF Ω P N h
  have hL : C₁ * b^(-(5:ℝ)) ≤ ((n*(2*m) : ℕ) : ℝ) := by
    rw [← hY]; refine le_trans ?_ hn; linarith
  obtain ⟨e₂,e₃⟩ := excl 5 (by norm_num) b hb hb1 hd _ (n*(2*m)) (hwC.trans hn) hL s₀ i Ω P N h
  have real_bound (A : Set Ω) {a : ℝ} (ha : 0 ≤ a) (hA : P A ≤ ENNReal.ofReal a) :
      P.real A ≤ a :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hA).trans_eq (ENNReal.toReal_ofReal ha)
  exact ⟨p₁,p₂,by simpa only [NNReal.coe_natCast] using real_bound _ (Real.exp_pos _).le e₂,
    by simpa only [NNReal.coe_natCast] using real_bound _ (Real.exp_pos _).le e₃⟩

end TetrominoDeposition.Sh.Upright.Gain
