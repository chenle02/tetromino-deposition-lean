/-
Le Chen. Two bins joined with a small largest cost, with a probability that does not
depend on the size of that cost. Book, Chapter 16. The count of the records and of the
successful intervals is one exponential moment here, with a charge for each success.
-/
module

public import TetrominoDeposition.Shells.GainPeak
public import TetrominoDeposition.Shells.Common.PanelRecord
public import TetrominoDeposition.Shells.Common.PanelBin
public import TetrominoDeposition.Shells.Diameter.BinChernoff

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Shells.GainBins

open Cell (AxisZ)
open Diameter (panel Region ClockLaw Bins)
open Variables (Scales)
open Common (idx idx_mem site_bounds)
open Free (bin)
open GainPeak

variable {S : Scales} {s r v a : ℝ} {X : AxisZ}

/-- N consecutive pieces from y with total cost at most N b(s), at least half of
them with largest subcost at most r. -/
def Good (S : Scales) (v a s r : ℝ) (y : ℤ) (N : ℕ) (X : AxisZ) : Prop :=
  ∃ (q : ℕ → History) (x : ℕ → ℤ), x 0 = y ∧
    (∀ j < N, panel (a+j*s) s X (q j) ∧ (q j).start = x j ∧ (q j).finish = x (j+1)) ∧
    ∑ j ∈ Finset.range N, (q j).cost v ≤ N * S.B s ∧
    ∃ G ⊆ Finset.range N, (N:ℝ) ≤ 2*G.card ∧ ∀ j ∈ G, PeakAtMost v r (q j)

/-- The event that two bins are joined in the j-th interval. -/
def hit (S : Scales) (v a s r : ℝ) (y : ℤ) (j : ℕ) (i i' : ℤ) : Set AxisZ :=
  (joined_read v (a+j*s) s r (bin S s y i) (bin S s y i') univ).choose

lemma hit_reads (S : Scales) (v a s r : ℝ) (y : ℤ) (j : ℕ) (i i' : ℤ) :
    Reads (JoinedIn v (a+j*s) s r (bin S s y i) (bin S s y i') univ) (hit S v a s r y j i i') :=
  (joined_read v (a+j*s) s r (bin S s y i) (bin S s y i') univ).choose_spec

lemma bins_apart (hw : 1 ≤ S.W s) {y i i' x x' : ℤ} (hx : x ∈ bin S s y i)
    (hx' : x' ∈ bin S s y i') : |((i'-i:ℤ):ℝ)| ≤ |(x':ℝ)-x|/S.W s + 1 := by
  obtain ⟨h1,h2⟩ := site_bounds hx
  obtain ⟨h3,h4⟩ := site_bounds hx'
  have hW : 0 < S.W s := zero_lt_one.trans_le hw
  have hm : S.W s ≤ (⌈S.W s⌉:ℝ) := Int.le_ceil _
  set m : ℝ := (⌈S.W s⌉:ℝ)
  have hm0 : 0 < m := hW.trans_le hm
  have h5 : |((i'-i:ℤ):ℝ)| ≤ |(x':ℝ)-x|/m + 1 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hm0,sub_mul,one_mul,sub_le_iff_le_add,
      ← abs_of_pos hm0,← abs_mul,abs_of_pos hm0,abs_le]
    push_cast
    have h6 := neg_abs_le ((x':ℝ)-x)
    have h7 := le_abs_self ((x':ℝ)-x)
    constructor <;> nlinarith
  exact h5.trans (add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hW hm) le_rfl)

/-- One factor: the penalty of the bin and a charge for a success. -/
lemma moment {μ : Measure AxisZ} [IsProbabilityMeasure μ] {τ C Λ : ℝ}
    {Z : AxisZ → ℝ} (mZ : Measurable Z) (hi : Integrable (fun X => Real.exp (τ*Z X)) μ)
    (hC : (∫ X, Real.exp (τ*Z X) ∂μ) ≤ C) {A : Set AxisZ} (mA : MeasurableSet A)
    (hA : μ.real A ≤ Real.exp (-(2*τ*Λ))) :
    let V := fun X => Z X/4 + A.indicator (fun _ => Λ) X
    Integrable (fun X => Real.exp (τ*V X)) μ ∧ (∫ X, Real.exp (τ*V X) ∂μ) ≤ 2*C+3 := by
  intro V
  have mV : Measurable V := (mZ.div_const 4).add (measurable_const.indicator mA)
  let D := fun X => 2 + 2*Real.exp (τ*Z X) + A.indicator (fun _ => Real.exp (2*τ*Λ)) X
  have hD : ∀ X, Real.exp (τ*V X) ≤ D X := by
    intro X
    have small : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → Real.exp (c*(τ*Z X)) ≤ 1 + Real.exp (τ*Z X) := by
      intro c h0 h1
      rcases le_total 0 (τ*Z X) with h | h
      · have := Real.exp_le_exp.mpr (mul_le_of_le_one_left h h1)
        linarith
      · have := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos h0 h)
        linarith [Real.exp_pos (τ*Z X)]
    by_cases hX : X ∈ A
    · have e1 : Real.exp (τ*V X) = Real.exp (1/4*(τ*Z X)) * Real.exp (τ*Λ) := by
        simp only [V,indicator_of_mem hX]
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (1/2*(τ*Z X)) = Real.exp (1/4*(τ*Z X))^2 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have e3 : Real.exp (2*τ*Λ) = Real.exp (τ*Λ)^2 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have h1 := small (1/2) (by norm_num) (by norm_num)
      have h2 := Real.exp_pos (τ*Z X)
      simp only [D,indicator_of_mem hX]
      rw [e1,e3]
      nlinarith [sq_nonneg (Real.exp (1/4*(τ*Z X)) - Real.exp (τ*Λ)),
        sq_nonneg (Real.exp (1/4*(τ*Z X))),sq_nonneg (Real.exp (τ*Λ))]
    · have h1 := small (1/4) (by norm_num) (by norm_num)
      have h2 := Real.exp_pos (τ*Z X)
      simp only [D,V,indicator_of_notMem hX,add_zero]
      rw [show τ*(Z X/4) = 1/4*(τ*Z X) by ring]
      linarith
  have iA : Integrable (A.indicator fun _ => Real.exp (2*τ*Λ)) μ :=
    (integrable_const _).indicator mA
  have i1 : Integrable (fun X => 2 + 2*Real.exp (τ*Z X)) μ :=
    (integrable_const _).add (hi.const_mul 2)
  have iD : Integrable D μ := i1.add iA
  have iV : Integrable (fun X => Real.exp (τ*V X)) μ :=
    iD.mono' (Real.measurable_exp.comp (measurable_const.mul mV)).aestronglyMeasurable
      (ae_of_all _ fun X => by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact hD X)
  refine ⟨iV,(integral_mono iV iD hD).trans ?_⟩
  have e : (∫ X, D X ∂μ) = 2 + 2*(∫ X, Real.exp (τ*Z X) ∂μ) + μ.real A * Real.exp (2*τ*Λ) := by
    rw [show D = fun X => (2 + 2*Real.exp (τ*Z X)) +
        A.indicator (fun _ => Real.exp (2*τ*Λ)) X from rfl,
      integral_add i1 iA,integral_add (integrable_const _) (hi.const_mul 2),
      integral_const_mul,integral_indicator_const _ mA]
    simp
  have h1 : μ.real A * Real.exp (2*τ*Λ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; simp
  rw [e]
  linarith

/-- If every pair of bins is joined with a small probability, then a path with
many successful intervals is unlikely. The bound p₀ is independent of r. -/
theorem rare {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} (mf : Measurable f) (reg : ∀ᵐ w ∂P, RegularAxis (f w))
    (law : ClockLaw (P.map f)) {vel : ℝ → ℝ} (hS : S.Physical vel) (hB : Bins P f S v) :
    ∃ p₀ s₁ : ℝ, 0 < p₀ ∧ S.t₀ ≤ s₁ ∧ ∀ s, s₁ ≤ s → ∀ (N : ℕ), 1 ≤ N → ∀ (a r : ℝ) (y : ℤ),
      (∀ (j : ℕ) (i i' : ℤ), (P.map f).real (hit S v a s r y j i i') ≤ p₀) →
        P.real {w | Good S v a s r y N (f w)} ≤ Real.exp (-1) := by
  classical
  have hμ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  obtain ⟨τ,C,t₁,hτ,hC,ht₁,hZ⟩ := hB
  obtain ⟨K,hK,hunion⟩ := Common.penalized_union hτ (show 0 < 2*C+3 by positivity) 0
  let Λ := 2*K+1
  obtain ⟨s₂,hs₂⟩ := eventually_atTop.mp (hS.grow.eventually_ge_atTop 1)
  refine ⟨Real.exp (-(2*τ*Λ)),max t₁ s₂,Real.exp_pos _,ht₁.trans (le_max_left _ _),?_⟩
  intro s hs N hN a r y hp
  have hst : t₁ ≤ s := (le_max_left _ _).trans hs
  have hB1 : 1 ≤ S.B s := hs₂ s ((le_max_right _ _).trans hs)
  have hW : 1 ≤ S.W s := one_le_pow₀ hB1
  have hs0 : 0 < s := hS.t₀_pos.trans_le (ht₁.trans hst)
  choose Z mZ lZ iZ cZ bZ using fun (j : ℕ) (i : ℤ) => hZ s hst (a+j*s) (y+i*⌈S.W s⌉:ℤ)
  let V : ℕ → ℤ → ℤ → AxisZ → ℝ := fun j i i' X =>
    Z j i X/4 + (hit S v a s r y j i i').indicator (fun _ => Λ) X
  let b (d : Fin N → ℤ) (n : ℕ) := ∑ j ∈ Finset.range n, if h : j < N then d ⟨j,h⟩ else 0
  let E (d : Fin N → ℤ) := {X | K*N + (1/8)*∑ j, |(d j:ℝ)| <
    ∑ j : Fin N, V j (b d j) (b d (j.val+1)) X}
  have hE (d) : (P.map f).real (E d) ≤ ∏ j, Diameter.binWeight τ (2*C+3) K (d j) := by
    refine Diameter.bin_chernoff hτ d (Common.consecutive (u := a) law hs0 ?_ ?_) ?_
    · intro j
      exact ((mZ _ _).div_const 4).add (measurable_const.indicator (hit_reads _ _ _ _ _ _ _ _ _).1)
    · intro j X Y hX hY he
      have h1 := lZ j (b d j) X Y hX hY he
      have h2 := joined_local (D := ⟨a+(j:ℕ)*s,a+(j:ℕ)*s+s,univ⟩) le_rfl le_rfl subset_rfl
        (hit_reads S v a s r y j (b d j) (b d (j.val+1))) X Y hX hY he
      simp only [V,h1,indicator,eq_iff_iff.mp h2]
    · intro j
      exact moment (mZ _ _) (iZ _ _) (cZ _ _) (hit_reads _ _ _ _ _ _ _ _ _).1 (hp _ _ _)
  have hU : P.real (f ⁻¹' ⋃ d, E d) ≤ Real.exp (-1) := by
    have h1 := hunion N E hE
    have mE : ∀ d, MeasurableSet (E d) := fun d => measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun j _ =>
        ((mZ _ _).div_const 4).add (measurable_const.indicator (hit_reads _ _ _ _ _ _ _ _ _).1))
    rw [measureReal_def,Measure.map_apply mf (.iUnion mE)] at h1
    refine h1.trans ?_
    rw [neg_zero,zero_mul,Real.exp_zero,one_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hN))
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hU
  filter_upwards [reg,ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => bZ j i] with w hw hbd hx
  obtain ⟨q,x,hx0,hq,hsum,G,hG,hcard,hpeak⟩ := hx
  let i : ℕ → ℤ := fun j => idx S s y (x j)
  have hi0 : i 0 = 0 := by simp [i,idx,hx0]
  let d (j : Fin N) := i (j.val+1) - i j
  have hb (n : ℕ) (hn : n ≤ N) : b d n = i n := by
    unfold b
    rw [Finset.sum_congr (g := fun j => i (j+1)-i j) rfl (fun j hj =>
      dite_eq_left ((Finset.mem_range.mp hj).trans_le hn)),Finset.sum_range_sub,hi0,sub_zero]
  refine mem_iUnion.mpr ⟨d,?_⟩
  change K*N + (1/8)*∑ j, |(d j:ℝ)| < ∑ j : Fin N, V j (b d j) (b d (j.val+1)) (f w)
  have e1 : ∑ j : Fin N, V j (b d j) (b d (j.val+1)) (f w) =
      ∑ j ∈ Finset.range N, V j (i j) (i (j+1)) (f w) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => V j (i j) (i (j+1)) (f w))]
    exact Finset.sum_congr rfl fun j _ => by rw [hb _ j.isLt.le,hb _ j.isLt]
  have e2 : ∑ j, |(d j:ℝ)| = ∑ j ∈ Finset.range N, |((i (j+1)-i j:ℤ):ℝ)| :=
    Fin.sum_univ_eq_sum_range (fun j => |((i (j+1)-i j:ℤ):ℝ)|) N
  rw [e1,e2]
  have hBs : 0 < S.B s := zero_lt_one.trans_le hB1
  have hWs : 0 < S.W s := zero_lt_one.trans_le hW
  -- the displacements
  have h1 : ∑ j ∈ Finset.range N, |((i (j+1)-i j:ℤ):ℝ)| ≤
      ∑ j ∈ Finset.range N, (2*Z j (i j) (f w) + 2*((q j).cost v/S.B s) + 1) := by
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hq1,hq2,hq3⟩ := hq j (Finset.mem_range.mp hj)
    have m1 : x j ∈ bin S s y (i j) := idx_mem hW y (x j)
    have m2 : x (j+1) ∈ bin S s y (i (j+1)) := idx_mem hW y (x (j+1))
    have h2 := (hbd j (i j)).2 (q j) hq1 (by
      rw [hq2]
      obtain ⟨h3,h4⟩ := m1
      constructor
      · exact_mod_cast h3
      · have h5 : x j ≤ y+i j*⌈S.W s⌉+⌈S.W s⌉-1 := by
          have : (i j+1)*⌈S.W s⌉ = i j*⌈S.W s⌉+⌈S.W s⌉ := by ring
          omega
        have h6 : (x j:ℝ) ≤ ((y+i j*⌈S.W s⌉:ℤ):ℝ)+⌈S.W s⌉-1 := by exact_mod_cast h5
        linarith [Int.ceil_lt_add_one (S.W s)])
    have h3 := bins_apart hW m1 m2
    have h4 : |((q j).displacement:ℝ)|/(2*S.W s) = |(x (j+1):ℝ)-x j|/S.W s/2 := by
      rw [History.displacement,hq2,hq3,Int.cast_sub,div_div,mul_comm (2:ℝ)]
    rw [h4] at h2
    linarith
  have h2 : ∑ j ∈ Finset.range N, (q j).cost v/S.B s ≤ N := by
    rw [← Finset.sum_div,div_le_iff₀ hBs]; exact hsum
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h1
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h1
  -- the charges
  have h3 : ∑ j ∈ Finset.range N, V j (i j) (i (j+1)) (f w) =
      (∑ j ∈ Finset.range N, Z j (i j) (f w))/4 + ∑ j ∈ Finset.range N,
        (hit S v a s r y j (i j) (i (j+1))).indicator (fun _ => Λ) (f w) := by
    rw [Finset.sum_div,← Finset.sum_add_distrib]
  have hΛ : 0 < Λ := by simp only [Λ]; positivity
  have h4 : (G.card:ℝ)*Λ ≤ ∑ j ∈ Finset.range N,
      (hit S v a s r y j (i j) (i (j+1))).indicator (fun _ => Λ) (f w) := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hG
      fun j _ _ => indicator_nonneg (fun _ _ => hΛ.le) _)
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_
    obtain ⟨hq1,hq2,hq3⟩ := hq j (Finset.mem_range.mp (hG hj))
    have : f w ∈ hit S v a s r y j (i j) (i (j+1)) := ((hit_reads _ _ _ _ _ _ _ _ _).2 _ hw).mpr
      ⟨q j,hq1,hq2 ▸ idx_mem hW y (x j),hq3 ▸ idx_mem hW y (x (j+1)),
        fun _ _ => mem_univ _,hpeak j hj⟩
    rw [indicator_of_mem this]
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h5 : (N:ℝ)*Λ ≤ 2*(G.card*Λ) := by
    calc _ ≤ 2*G.card*Λ := mul_le_mul_of_nonneg_right hcard hΛ.le
      _ = _ := by ring
  have h6 : (N:ℝ)*Λ = 2*(K*N)+N := by simp only [Λ]; ring
  rw [h3]
  linarith

end TetrominoDeposition.Shells.GainBins
