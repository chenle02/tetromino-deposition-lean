/- Le Chen. T:sh-order. -/
module

public import TetrominoDeposition.Sh.AnchorTails
public import TetrominoDeposition.Ring.Join.LastStage
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Anchor

open Graphical Cell

variable {ρ u v g g' : ℝ} {side : EndFixed}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

lemma real_mono {A B : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ B) : P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

lemma move_span (a c : Time) : span (moveWindow a (initialWindow c)) = c := by
  change a + c - (a + 0) = c
  rw [add_zero,add_tsub_cancel_left]

/-- A path from a given site to a site at distance k in time c exists with chance one half. -/
lemma miss_half (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (z : ℤ) (a c : Time)
    {k : ℕ} (hk : (k:ℝ) ≤ c/2) (hc : 8 ≤ (c:ℝ)) :
    P.real {ω | fan ρ (N ω) (moveWindow a (initialWindow c)) z side (-k) < 0} ≤ 1/2 := by
  have hl := ((anchorReaches ρ hρ).2 _ P N h side (moveWindow a (initialWindow c)) z).2
  rw [move_span] at hl
  let R := fun ω => reachLeft ρ side (N ω) (moveWindow a (initialWindow c)) z
  have h₁ : P.real {ω | fan ρ (N ω) (moveWindow a (initialWindow c)) z side (-k) < 0} ≤
      P.real {ω | R ω ≤ k} := by
    refine real_mono ((search_event h).mono fun ω e hω => ?_)
    have := mt (reach_left_iff (w:=moveWindow a (initialWindow c)) (z:=z) (side:=side)
      (unit_mem hρ) e.1 e.2 k).mp (not_le.mpr hω)
    exact (not_le.mp this).le
  have h₂ : P.real {ω | R ω ≤ k} = (poissonMeasure c).real {j | j ≤ k} := by
    rw [measureReal_def,measureReal_def,← hl.map_eq,
      Measure.map_apply_of_aemeasurable hl.aemeasurable (MeasurableSet.of_discrete)]
    rfl
  rw [h₂] at h₁
  refine h₁.trans ((Ring.Join.poisson_lower c k hk).trans ?_)
  exact (Real.exp_le_exp.mpr (by linarith)).trans Real.exp_neg_one_lt_half.le

lemma slope_opposite (side : EndFixed) (u : ℝ) (i : ℤ) :
    slope (opposite side) u * ((-i : ℤ) : ℝ) = slope side u * i := by
  cases side <;> simp [slope,opposite]

lemma slope_abs (side : EndFixed) (u : ℝ) : |slope side u| = |u| := by
  cases side <;> simp [slope]

/-- A good value at one fixed offset is a good score at the opposite end. -/
lemma offset_score (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (u b : ℝ)
    (T : Time) (i : ℤ) :
    P.real {ω | 0 ≤ fan ρ (N ω) (initialWindow T) 0 side i ∧
      b ≤ fan ρ (N ω) (initialWindow T) 0 side i + slope side u * i} ≤
      P.real {ω | b ≤ scoreIn ρ N (opposite side) u T ω} := by
  let S : Set ℝ := {x | 0 ≤ x ∧ b ≤ x + slope side u * i}
  have mS : MeasurableSet S := (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_le measurable_const (measurable_id.add_const _))
  have e := (fan_swap hρ h (initialWindow T) side i).measure_mem_eq mS
  have e' : P.real {ω | 0 ≤ fan ρ (N ω) (initialWindow T) 0 side i ∧
      b ≤ fan ρ (N ω) (initialWindow T) 0 side i + slope side u * i} =
      P.real ((fun ω => fan ρ (N ω) (initialWindow T) 0 (opposite side) (-i)) ⁻¹' S) :=
    congrArg ENNReal.toReal e
  rw [e']
  refine real_mono ((search_event h).mono fun ω e hω => ?_)
  have hb := ((score_attained (z:=0) (w:=initialWindow T) (side:=opposite side) (u:=u)
    (unit_mem hρ) e.1 e.2).2 (-i) hω.1).1
  rw [slope_opposite] at hb
  exact hω.2.trans hb

/-- A good score at one end gives a good score at the other end after a short extension. The
extension leads to a site of a coarse lattice, so few sites count. -/
lemma side_bridge (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (u : ℝ)
    {t c : Time} {H J : ℕ} (hH : 0 < H) (hHc : (H:ℝ) ≤ c/2) (hc : 8 ≤ (c:ℝ)) (a : ℝ) :
    P.real {ω | a ≤ scoreIn ρ N side u t ω} ≤
      2 * (P.real {ω | (J*H : ℝ) ≤ extent (anchorSearch side (N ω) (near side t c) 0)} +
        (2*J+1) * P.real {ω | a - |u| *H ≤ scoreIn ρ N (opposite side) u (t+c) ω}) := by
  have hρ' := unit_mem hρ
  have ev := search_event h
  obtain ⟨X,Y,w₁,w₂,hX,hY,hi,⟨e₁,p₁⟩,-,p₂⟩ := legs hρ h side t c
  let F := fun n => (readField ρ n 0 w₁).2 side u
  have mF : Measurable F := score_meas ρ side 0 u w₁
  let k : ℤ → ℕ := fun i => (i % (H:ℤ)).toNat
  have hH' : (0:ℤ) < H := by exact_mod_cast hH
  have hk (i : ℤ) : (k i : ℤ) = i % H := Int.toNat_of_nonneg (Int.emod_nonneg _ hH'.ne')
  have hkH (i : ℤ) : k i ≤ H := by
    have := Int.emod_lt_of_pos i hH'
    have := hk i
    omega
  let V := fun (i : ℤ) n => pairRead ρ w₂ n (side.start (0+i) (-(k i))) (side.finish (0+i) (-(k i)))
  have mV (i : ℤ) : Measurable (V i) := pairRead_meas ρ w₂ _ _
  have eV : ∀ᵐ ω ∂P, ∀ i, V i (Y ω) = fan ρ (N ω) (far side t c) (0+i) side (-(k i)) :=
    p₂.mono fun ω e i => e _ _
  let G := {ω | a ≤ F (X ω)}
  have mG : MeasurableSet {n | a ≤ F n} := measurableSet_le measurable_const mF
  let Bad := {ω | a ≤ F (X ω) ∧ ∀ i, X ω ∈ winning ρ side 0 u w₁ i → V i (Y ω) < 0}
  have mBad : MeasurableSet Bad := by
    have e : Bad = X ⁻¹' {n | a ≤ F n} ∩
        ⋂ i, ((X ⁻¹' winning ρ side 0 u w₁ i)ᶜ ∪ Y ⁻¹' {n | V i n < 0}) := by
      ext ω
      simp only [Bad,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_iInter,mem_union,
        mem_compl_iff,imp_iff_not_or]
    rw [e]
    exact (hX mG).inter (MeasurableSet.iInter fun i =>
      (hX (winning_meas ρ side 0 u w₁ i)).compl.union
        (hY (measurableSet_lt (mV i) measurable_const)))
  have cover : ∀ᵐ ω ∂P, ∃ i, X ω ∈ winning ρ side 0 u w₁ i := by
    filter_upwards [ev,e₁,p₁] with ω e h₁ h₂
    obtain ⟨i,hi,hs⟩ := (score_attained (z:=0) (w:=near side t c) (side:=side) (u:=u)
      hρ' e.1 e.2).1
    refine ⟨i,(h₂ _ _).symm ▸ hi,?_⟩
    rw [h₁,h₂]
    exact hs
  have half (i : ℤ) : ∫⁻ ω, {n | V i n < 0}.indicator 1 (Y ω) ∂P ≤ ENNReal.ofReal (1/2) := by
    have m : MeasurableSet (Y ⁻¹' {n | V i n < 0}) :=
      hY (measurableSet_lt (mV i) measurable_const)
    have e : ∫⁻ ω, {n | V i n < 0}.indicator 1 (Y ω) ∂P = P (Y ⁻¹' {n | V i n < 0}) :=
      lintegral_indicator_one m
    rw [e,← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (le_trans (real_mono ?_)
      (miss_half hρ h side (0+i) (farStart side t) c (k := k i)
        ((Nat.cast_le.mpr (hkH i)).trans hHc) hc))
    filter_upwards [eV] with ω e hω
    exact (e i) ▸ hω
  have key : P.real Bad ≤ P.real G * (1/2) := by
    have := choice_mul hX hY hi (winning_meas ρ side 0 u w₁) cover
      (K := {n | a ≤ F n}.indicator 1) (measurable_one.indicator mG)
      (V := fun i => {n | V i n < 0}.indicator 1)
      (fun i => measurable_one.indicator (measurableSet_lt (mV i) measurable_const)) half
      (W := Bad.indicator 1) (ae_of_all _ fun ω i hω => by
        by_cases hb : ω ∈ Bad
        · have h₁ : X ω ∈ {n | a ≤ F n} := hb.1
          have h₂ : Y ω ∈ {n | V i n < 0} := hb.2 i hω
          rw [indicator_of_mem hb,indicator_of_mem h₁,indicator_of_mem h₂]
          simp
        · rw [indicator_of_notMem hb]
          exact zero_le)
    have eG : ∫⁻ ω, {n | a ≤ F n}.indicator 1 (X ω) ∂P = P G := lintegral_indicator_one (hX mG)
    rw [lintegral_indicator_one mBad,eG] at this
    have r := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
      this
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at r
  let W := initialWindow (t+c)
  let D := {ω | (J*H : ℝ) ≤ extent (anchorSearch side (N ω) (near side t c) 0)}
  let Q := fun j : ℤ => {ω | 0 ≤ fan ρ (N ω) W 0 side (H*j) ∧
    a - |u| *H ≤ fan ρ (N ω) W 0 side (H*j) + slope side u * ((H*j : ℤ) : ℝ)}
  have split : P.real G ≤ P.real (Bad ∪ (D ∪ ⋃ j ∈ Finset.Icc (-(J:ℤ)) J, Q j)) := by
    refine real_mono ?_
    filter_upwards [ev,p₁,eV] with ω e h₂ h₃ hG
    by_cases hB : ω ∈ Bad
    · exact Or.inl hB
    by_cases hD : ω ∈ D
    · exact Or.inr (Or.inl hD)
    refine Or.inr (Or.inr ?_)
    obtain ⟨i,hw,hV⟩ : ∃ i, X ω ∈ winning ρ side 0 u w₁ i ∧ 0 ≤ V i (Y ω) := by
      by_contra! hno
      exact hB ⟨hG,hno⟩
    obtain ⟨hf,hs⟩ := hw
    rw [h₂] at hf hs
    rw [h₃] at hV
    have hf' : 0 ≤ fan ρ (N ω) (near side t c) 0 side i := hf
    have hs' : F (X ω) = fan ρ (N ω) (near side t c) 0 side i + slope side u * i := hs
    have hj := join_fan hρ' e.1 t c hf' hV
    have hd := ((score_attained (z:=0) (w:=near side t c) (side:=side) (u:=0)
      hρ' e.1 e.2).2 i hf').2.1
    have hd' : |i| < (J:ℤ)*H := by
      have hD' : ((extent (anchorSearch side (N ω) (near side t c) 0) : ℕ) : ℝ) < J*H :=
        not_le.mp hD
      have : extent (anchorSearch side (N ω) (near side t c) 0) < J*H := by exact_mod_cast hD'
      exact hd.trans_lt (by exact_mod_cast this)
    have hq : i + -(k i : ℤ) = H*(i/H) := by
      rw [hk]
      linarith [Int.emod_add_mul_ediv i H]
    rw [hq] at hj
    have ha := abs_lt.mp hd'
    refine mem_iUnion₂.mpr ⟨i/H,Finset.mem_Icc.mpr ⟨?_,?_⟩,(add_nonneg hf' hV).trans hj,?_⟩
    · exact (Int.le_ediv_iff_mul_le hH').mpr (by linarith)
    · exact (Int.ediv_lt_of_lt_mul hH' ha.2).le
    · have hG' : a ≤ F (X ω) := hG
      have hx : ((H*(i/H) : ℤ) : ℝ) = i - k i := by
        rw [← hq]
        push_cast
        ring
      have hm : slope side u * (k i : ℝ) ≤ |u| * H := by
        refine (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)).trans ?_
        rw [slope_abs]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hkH i)) (abs_nonneg u)
      rw [hx,mul_sub]
      linarith
  have sum : P.real (⋃ j ∈ Finset.Icc (-(J:ℤ)) J, Q j) ≤
      (2*J+1) * P.real {ω | a - |u| *H ≤ scoreIn ρ N (opposite side) u (t+c) ω} := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ =>
      offset_score hρ h side u (a - |u| *H) (t+c) (H*j)).trans_eq ?_
    rw [nsmul_eq_mul,Int.card_Icc]
    congr 1
    have : ((J:ℤ) + 1 - -(J:ℤ)).toNat = 2*J+1 := by omega
    rw [this]
    push_cast
    rfl
  have law : P.real {ω | a ≤ scoreIn ρ N side u t ω} = P.real G := by
    have e := (IdentDistrib.of_ae_eq (mF.comp hX).aemeasurable
      (e₁.mono fun ω e => congrArg (fun p => p.2 side u) (e 0) : (F ∘ X) =ᵐ[P]
        fun ω => score ρ (N ω) full 0 (near side t c) side u)).trans
      (score_move hρ h 0 (nearStart side c) t side u)
    exact (congrArg ENNReal.toReal (e.measure_mem_eq (measurableSet_Ici (a := a)))).symm
  rw [law]
  have u₁ := measureReal_union_le (μ := P) Bad (D ∪ ⋃ j ∈ Finset.Icc (-(J:ℤ)) J, Q j)
  have u₂ := measureReal_union_le (μ := P) D (⋃ j ∈ Finset.Icc (-(J:ℤ)) J, Q j)
  change P.real G ≤ 2 * (P.real D + _)
  linarith

/-- The depth of a window rarely exceeds a large multiple of its duration. -/
lemma depth_rare (h : Clocks P N) (side : EndFixed) (a t : Time) {K : ℝ} (hK : 0 < K) :
    P.real {ω | K ≤ extent (anchorSearch side (N ω) (moveWindow a (initialWindow t)) 0)} ≤
      3 * Real.exp 1 * t / K := by
  obtain ⟨-,-,hi,hm,-⟩ := depth_bound h side (moveWindow a (initialWindow t)) 0
  rw [move_span] at hm
  have := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun ω => (extent (anchorSearch side (N ω) (moveWindow a (initialWindow t)) 0) : ℝ))
    (ae_of_all _ fun _ => Nat.cast_nonneg _) hi K
  rw [le_div_iff₀ hK]
  linarith

/-- The speed from one end is at most the speed from the other end. -/
lemma speed_le (hρ : ρ ∈ Ioc (0 : ℝ) 1) (h : Clocks P N) (side : EndFixed) (u : ℝ)
    (hg : IsLUB ((fun t : Time => fieldMean ρ P N side 0 t u/t) '' Ioi 0) g)
    (hg' : IsLUB ((fun t : Time => fieldMean ρ P N (opposite side) 0 t u/t) '' Ioi 0) g') :
    g ≤ g' := by
  by_contra! hlt
  let Δ := g - g'
  have hΔ : 0 < Δ := sub_pos.mpr hlt
  let q := |u| + |g'| + Δ
  have hq : 0 < q := by positivity
  let δ := Δ/(4*q)
  have hδ : 0 < δ := by positivity
  have hδq : δ*q = Δ/4 := by
    simp only [δ]
    field_simp
  obtain ⟨J,hJ⟩ := exists_nat_ge (96*Real.exp 1/δ)
  have hJ' : 96*Real.exp 1 ≤ J*δ := (div_le_iff₀ hδ).mp hJ
  have hJ0 : (0:ℝ) < J := (by positivity : 0 < 96*Real.exp 1/δ).trans_le hJ
  let d : Time := ⟨δ,hδ.le⟩
  have hd : (d:ℝ) = δ := rfl
  have grow : Tendsto (fun t : Time => t + d*t) atTop atTop :=
    tendsto_atTop_mono (fun t => le_self_add) tendsto_id
  have up := ((upper_tail hρ h (opposite side) u hg' (show 0 < Δ/4 by linarith)).comp
    grow).const_mul (2*(J:ℝ)+1)
  have low := lower_tail hρ h side u hg (show 0 < Δ/4 by linarith)
  rw [mul_zero] at up
  obtain ⟨t,h₁,h₂,h₃⟩ := ((up.eventually_lt_const (show (0:ℝ) < 1/8 by norm_num)).and
    ((low.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)).and
      (time_atTop.eventually_ge_atTop (8/δ)))).exists
  have h₄ : 8 ≤ δ*t := by
    have := (div_le_iff₀ hδ).mp h₃
    linarith
  have ht : (0:ℝ) < t := (by positivity : 0 < 8/δ).trans_le h₃
  let H := ⌊δ*t/2⌋₊
  have hH₁ : (H:ℝ) ≤ δ*t/2 := Nat.floor_le (by positivity)
  have hH₂ : δ*t/4 ≤ H := by
    have := Nat.lt_floor_add_one (δ*t/2)
    simp only [H]
    linarith
  have hH : 0 < H := by
    have : (0:ℝ) < H := by linarith
    exact_mod_cast this
  have hc : ((d*t : Time) : ℝ) = δ*t := by rw [NNReal.coe_mul,hd]
  have key := side_bridge hρ h side u (t:=t) (c:=d*t) (J:=J) hH (by rwa [hc]) (by rwa [hc])
    ((g-Δ/4)*t)
  have rare : P.real {ω | (J*H : ℝ) ≤ extent (anchorSearch side (N ω) (near side t (d*t)) 0)} ≤
      1/8 := by
    have hJH : (0:ℝ) < J*H := mul_pos hJ0 (by exact_mod_cast hH)
    refine (depth_rare h side (nearStart side (d*t)) t hJH).trans ?_
    rw [div_le_iff₀ hJH]
    have a₁ := mul_le_mul_of_nonneg_left hH₂ hJ0.le
    have a₂ := mul_le_mul_of_nonneg_right hJ' ht.le
    nlinarith
  have shift : P.real {ω | (g-Δ/4)*t - |u| *H ≤ scoreIn ρ N (opposite side) u (t+d*t) ω} ≤
      P.real {ω | (g'+Δ/4)*((t+d*t : Time) : ℝ) ≤ scoreIn ρ N (opposite side) u (t+d*t) ω} := by
    refine measureReal_mono fun ω hω => ?_
    rw [mem_ofPred_eq] at hω ⊢
    refine le_trans ?_ hω
    rw [NNReal.coe_add,hc]
    have b₁ : |u| *H ≤ |u| *(δ*t/2) := mul_le_mul_of_nonneg_left hH₁ (abs_nonneg u)
    have b₂ : g'*(δ*t) ≤ |g'| *(δ*t) := mul_le_mul_of_nonneg_right (le_abs_self g') (by positivity)
    have b₃ : (δ*q)*t = Δ/4*t := by rw [hδq]
    have b₄ : g = g' + Δ := by simp [Δ]
    have b₅ : 0 ≤ |u| *(δ*t) := by positivity
    have b₆ : 0 ≤ Δ*(δ*t) := by positivity
    have b₇ : 0 < Δ*t := mul_pos hΔ ht
    simp only [q] at b₃
    rw [b₄]
    nlinarith
  have total : 1 ≤ P.real {ω | (g-Δ/4)*t ≤ scoreIn ρ N side u t ω} +
      P.real {ω | scoreIn ρ N side u t ω ≤ (g-Δ/4)*t} := by
    refine le_trans ?_ (measureReal_union_le _ _)
    rw [show {ω | (g-Δ/4)*t ≤ scoreIn ρ N side u t ω} ∪
      {ω | scoreIn ρ N side u t ω ≤ (g-Δ/4)*t} = univ from
      eq_univ_of_forall fun ω => (le_total ((g-Δ/4)*t) (scoreIn ρ N side u t ω)).imp id id]
    simp
  have shift' := mul_le_mul_of_nonneg_left shift (show 0 ≤ 2*(J:ℝ)+1 by positivity)
  have h₁' : (2*(J:ℝ)+1) * P.real {ω | (g'+Δ/4)*((t+d*t : Time) : ℝ) ≤
      scoreIn ρ N (opposite side) u (t+d*t) ω} < 1/8 := h₁
  linarith

end TetrominoDeposition.Sh.Anchor
