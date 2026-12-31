/- Le Chen. I12b sharp. Moment estimate with common constants. Adapted from Exchange.CutsMoments. -/
module

public import TetrominoDeposition.Sh.UprightCutCount.Origin
public import TetrominoDeposition.Sh.UprightCutCount.Encounter
public import TetrominoDeposition.Sh.UprightCutCount.Scale
public import TetrominoDeposition.Sh.UprightCutCount.Reached
public import TetrominoDeposition.Sh.UprightCutCount.Small
public import TetrominoDeposition.Sh.UprightCutCount.Bounds

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts.B2

open Shells Shells.Count
open Exchange Exchange.Moments
open Graphical (Clocks Counts Time)
open Cell (AxisZ)
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

open Variables (indices radius)
open scoped ENNReal
set_option maxHeartbeats 1600000 in
/-- All thresholds are chosen before the data, the clock space and the experiment. -/
theorem integer_bound {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v)
    (hV : Swaps.Estimates.{u} S (v 0)) (hE : Counting.Estimate.{u} S (v 0))
    (hRead : Readers) (hSize : SizeTails.{u} S) (hCrude : Crude.{u} S) (hEarly : Cuts.Early.{u} S)
    {C₀ c₀ D ε : ℝ} (hC₀ : 2 ≤ C₀) (hc₀ : 0 < c₀) (hD : 1 ≤ D) (hε : 0 < ε)
    {k : ℕ} (hk : 0 < k) :
    ∃ B n₀ : ℝ, 0 < B ∧ 1 ≤ n₀ ∧
    ∀ d : Data, n₀ ≤ d.n → d.Allowed S C₀ c₀ →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      ∫⁻ ω, ‖d.count D (N ω)‖ₑ ^ k ∂P ≤ ENNReal.ofReal (B*d.n^ε) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hC₀' : 0 < C₀ := by linarith
  let J : ℝ := 2*C₀*(2*k)
  have hJ0 : 0 < J := by unfold J; positivity
  let a := 2*C₀+1
  have ha : 1 < a := by unfold a; linarith
  let e : ℝ := min (1/8) (ε/(4*k))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1/8 := min_le_left _ _
  have he2 : (3*k+1)*e ≤ ε := by
    have h1 : e*(4*k) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h2 : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  obtain ⟨Cs,c,n₁,hCs,hc,_,hT⟩ := hSize C₀ c₀ hC₀ hc₀
  obtain ⟨C,A,hC,hA,hR⟩ := common_origin (d := e/2) (e := e) (p := a)
    (by linarith) (by linarith) (by linarith) hV (J := J+a) (by linarith)
  let M := ⌈(J+a)/(e-e/2)⌉₊
  obtain ⟨G,hGr⟩ := hE C hC k hk ((1/2)^(2*(M+1))) (by positivity)
  obtain ⟨K,hK,hGr⟩ := hGr 4
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp hGr
  obtain ⟨Cw,hCw,hw⟩ := weight_upper (d := e/2) (e := e) hS
  obtain ⟨C₁,n₂,hC₁,_,hEa⟩ := hEarly C₀ c₀ D (1/2) J hC₀ hc₀ hD (by norm_num) hJ0
  obtain ⟨B,n₃,hB,_,hcr⟩ := hCrude C₀ c₀ ((2*k:ℕ):ℝ) hC₀ hc₀ (by exact_mod_cast
    (show 1 ≤ 2*k by omega))
  let L := C₁+Cs+A+2^M+B^(2*k)
  let U := Cw^k*(K.toReal+1)
  have hL : 0 < L := by unfold L; positivity
  have hU : 0 < U := by unfold U; positivity
  refine ⟨L+U,?_⟩
  suffices ∀ᶠ n : ℝ in atTop, ∀ d : Data, d.n = n → d.Allowed S C₀ c₀ →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        ∫⁻ ω, ‖d.count D (N ω)‖ₑ ^ k ∂P ≤ ENNReal.ofReal ((L+U)*d.n^ε) by
    obtain ⟨n₀,hu⟩ := eventually_atTop.mp (this.and (eventually_ge_atTop 1))
    exact ⟨n₀,by positivity,(hu _ le_rfl).2,fun d hd => (hu d.n hd).1 d rfl⟩
  filter_upwards [room_at (c₀ := c₀) (J := J) hS hC₀ hD he he1 hCs hc,
    eventually_ge_atTop n₁,eventually_ge_atTop n₂,eventually_ge_atTop n₃,
    hR,(tendsto_rpow_atTop (half_pos he)).eventually_ge_atTop r₀]
    with n hs h₁ h₂ h₃ hR hr d hn' hd Ω _ P _ N hN
  subst n
  have hs := hs d rfl hd
  obtain ⟨V,W,_,_,hv,hT⟩ := hT d h₁ hd
  have hT := hT Ω P N hN d.H d.H.2
  have hgap : d.a ≤ eta S * (1/2) / 2 := by linarith [hd.2.2.2.1.2]
  have hEa := (hEa d h₂ hd hgap Ω P N hN).2
  obtain ⟨hf,hf'⟩ := hcr d h₃ hd D hD Ω P N hN
  have hR := hR Ω P N hN
  have hm : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hN
  have hst := Cell.stored_meas hm
  have hQ : IsProbabilityMeasure (P.map (recOf N)) :=
    (Measure.isProbabilityMeasure_map_iff hst.aemeasurable).mpr inferInstance
  have hpr : MeasurePreserving (recOf N) P (P.map (recOf N)) := ⟨hst,rfl⟩
  let μ := pairLaw P N
  have hlaw : Diameter.ClockLaw μ := by
    have h := clockLawSupply.{u} axisShift.{u} 1 Ω P N (fun _ => full) hm
    change Diameter.ClockLaw ((P.map (recOf N)).prod (P.map (recOf N)))
    rw [← (hpr.prod hpr).map_eq]
    exact h
  have hn := hs.one
  have hn0 := zero_lt_one.trans_le hn
  let I := indices (e/2) e d.n
  let O := origins d Cs
  have hOc : (O.card:ℝ) ≤ d.n^a := hs.card
  have hpl {q : ℤ × ℤ} (hq : q ∈ O) := place hs he.le hCs hq
  have hrad (j : ℕ) (hjI : j ∈ I) :=
    hr₀ (radius j) (hr.trans (index_radius hn he.le hjI).1) Ω P N hN
  have hrp (j : ℕ) : (0:ℝ) < radius j := by rw [radius]; positivity
  have hW (j : ℕ) : 0 < S.W (radius j) := pow_pos (hS.pos _ (hrp j)) 2
  have hEv (j : ℕ) : ∃ Ev : Centre → Set AxisZ, (∀ z, MeasurableSet (Ev z)) ∧ (j ∈ I →
      (∀ z X, RegularAxis X → (X ∈ Ev z ↔ Counting.Evidence (v 0) d.H (radius j) (S.B (radius j))
        (S.W (radius j)) C z X (lists d.list).rewards)) ∧
      ∀ Z : Finset Centre, Packed d.H (radius j) (S.W (radius j)) 4 (Subtype.val : ↥Z → Centre) →
        ∫⁻ X, passed Ev (G (radius j)) Z X ^ k ∂μ ≤ K) := by
    by_cases hjI : j ∈ I
    · obtain ⟨hG1,hU⟩ := hrad j hjI
      obtain ⟨Ev,h1,h2,h3⟩ := scale_bound hN (fun z => (hG1 z).1) hU d.H d.list
      exact ⟨Ev,h1,fun _ => ⟨h2,h3⟩⟩
    · exact ⟨fun _ => ∅,fun _ => MeasurableSet.empty,fun h => absurd h hjI⟩
  choose Ev hEm hEv using hEv
  -- the rare events
  obtain ⟨X,hX,hXa⟩ := shifted hm d.H
  choose H hHm hH using fun q : ℤ × ℤ =>
    hit_reads d.H (d.slack D) (d.slack D) q.1 q.2 (lists d.list)
  let ce (j : ℕ) (q : ℤ × ℤ) := centre (radius j) (S.W (radius j)) q.1 q.2
  let F₁ (q : ℤ × ℤ) : Set AxisZ := H q ∩ {Y | Few I ((I.card+1)/2) fun j => Y ∈ Ev j (ce j q)}
  let F₂ (q : ℤ × ℤ) : Set AxisZ := {Y | ∃ U : Finset ↥I, (I.card+1)/2 ≤ U.card ∧
    ∀ j ∈ U, Y ∉ G (radius j.val) (ce j.val q)}

  let E₁ := {ω | d.early D (1/2) (N ω)}
  let E₂ := {ω | Cs*(d.H:ℝ)+d.H < max (V (N ω)+W (N ω)) (d.portSize (N ω))}
  let Bad : Set (Ω × Ω) := ({w | w.2 ∈ E₁} ∪ {w | w.2 ∈ E₂}) ∪
    ((⋃ q ∈ O, X ⁻¹' F₁ q) ∪ ⋃ q ∈ O, X ⁻¹' F₂ q)
  have hF₁ (q : ℤ × ℤ) (hq : q ∈ O) : μ (F₁ q) ≤ ENNReal.ofReal (A*d.n^(-(J+a))) := by
    refine hR d.H (d.slack D) (d.slack D) q.1 q.2 (lists d.list) (hpl hq) _
      ((hHm q).inter (few_reads I _ fun j _ => hEm j _)) fun Y hY hr => ⟨(hH q Y hr).mp hY.1,?_⟩
    refine lt_of_le_of_lt (Finset.card_le_card fun j hj => ?_) hY.2
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨h1,((hEv j h1).1 _ Y hr).mpr h2⟩
  have hF₂ (q : ℤ × ℤ) (_hq : q ∈ O) : μ (F₂ q) ≤ ENNReal.ofReal (2^M*d.n^(-(J+a))) :=
    (failures_rare hlaw (W := S.W) (G := G) (J := I) (fun j hj => (hrad j hj).1) q.1 q.2
      ((I.card+1)/2)).trans (tests_small hn (by linarith) (by linarith) M (Nat.le_ceil _))
  have hBad : (P.prod P) Bad ≤ ENNReal.ofReal ((C₁+Cs+A+2^M)*d.n^(-J)) := by
    have h1 : (P.prod P) {w | w.2 ∈ E₁} ≤ ENNReal.ofReal (C₁*d.n^(-J)) := by
      rw [second_le,← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hEa
    have h2 : (P.prod P) {w | w.2 ∈ E₂} ≤ ENNReal.ofReal (Cs*d.n^(-J)) := by
      rw [second_le,← ofReal_measureReal]
      exact (ENNReal.ofReal_le_ofReal hT).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs.tail hCs.le))
    have h3 := union_real hX O F₁ hn0 hOc hF₁
    have h4 := union_real hX O F₂ hn0 hOc hF₂
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add h1 h2)) ((measure_union_le _ _).trans (add_le_add h3 h4))).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  let Sm (Y : AxisZ) : ℝ≥0∞ := ∑ j ∈ I, ((2^j*⌈S.W (radius j)⌉.toNat:ℕ):ℝ≥0∞)*
    passed (Ev j) (G (radius j)) (gridOf S O j) Y
  -- off the rare events
  have hoff : ∀ᵐ w ∂P.prod P, ‖d.count D (N w.2)‖ₑ ^ k ≤
      Bad.indicator (fun w => ‖d.count D (N w.2)‖ₑ ^ k) w + Sm (X w) ^ k := by
    filter_upwards [hXa, Measure.quasiMeasurePreserving_snd.ae (Graphical.depth_and_good hN).2] with w hw hg
    by_cases hwB : w ∈ Bad
    · rw [indicator_of_mem hwB]; exact le_self_add
    rw [indicator_of_notMem hwB,zero_add]
    simp only [Bad,mem_union,not_or,mem_iUnion,not_exists] at hwB
    obtain ⟨⟨b1,b2⟩,b3,b4⟩ := hwB
    rw [count_enorm hRead hg]
    refine pow_le_pow_left ?_ k

    have hqO {q : ℤ × ℤ} (hq : q ∈ d.pairs (d.slack D) (N w.2)) : q ∈ O :=
      in_box (hv _ hg) b1 ((le_max_left _ _).trans (not_lt.mp b2)) hq
    refine count_grid (T := d.pairs (d.slack D) (N w.2)) hW (fun q hq => hqO hq)
      (fun q hq hfew => ?_) (fun q hq hfail => b4 q (hqO hq) hfail)
    exact b3 q (hqO hq) ⟨(hH q _ hw.1).mpr (hit_of_pair hw.2.1 hq),hfew⟩
  -- the two integrals
  have hSm : Measurable fun Y => Sm Y ^ k :=
    (Finset.measurable_fun_sum _ fun j hj =>
      (passed_meas (hEm j) (fun z => ((hrad j hj).1 z).1) _).const_mul _).pow_const k
  have hgood : ∫⁻ Y, Sm Y ^ k ∂μ ≤ ENNReal.ofReal (Cw^k*(K.toReal+1)*d.n^ε) := by
    have h := good_sum (μ := μ) (I := I) (w := fun j => 2^j*⌈S.W (radius j)⌉.toNat)
      (f := fun j => passed (Ev j) (G (radius j)) (gridOf S O j))
      (fun j hj => passed_meas (hEm j) (fun z => ((hrad j hj).1 z).1) _) hk
      (a := d.n^e) (b := Cw*d.n^(2*e)) (by positivity) (by positivity) (K := K)
      (card_upper hn he.le)
      (fun j hj => hw d.n j hn hs.start he.le hj (by
        exact one_le_pow₀ (hs.slack j hj).2))
      (fun j hj => (hEv j hj).2 _ (grid_packed (hrp j) (hW j) _ fun z hz => by
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨⟨h1,h2⟩,-⟩ := mem_pairBox.mp hq
        refine ⟨q.1,q.2,rfl,?_,h2⟩
        exact (mul_le_mul_of_nonneg_left (index_radius hn he.le hj).2 (by norm_num)).trans
          (hs.room.trans h1)))
    refine h.trans ?_
    have h5 : (d.n^e)^(k+1)*(Cw*d.n^(2*e))^k = Cw^k*d.n^((3*k+1)*e) := by
      rw [mul_pow,← Real.rpow_mul_natCast hn0.le,← Real.rpow_mul_natCast hn0.le,mul_left_comm,
        ← Real.rpow_add hn0]
      congr 2; push_cast; ring
    rw [h5,← ENNReal.ofReal_toReal hK.ne,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    calc _ ≤ Cw^k*d.n^ε*(K.toReal+1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn he2) (by positivity)) (by linarith)
            ENNReal.toReal_nonneg (by positivity)
      _ = _ := by ring

  have hbad : ∫⁻ w, Bad.indicator (fun w => ‖d.count D (N w.2)‖ₑ ^ k) w ∂P.prod P ≤
      ENNReal.ofReal (L*d.n^ε) :=
    (discarded hk (by positivity) hB hn d.H.2 hd.2.2.1 rfl hf hf' hBad).trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hL.le (Real.one_le_rpow hn hε.le)))
  have hsnd : MeasurePreserving (Prod.snd : Ω × Ω → Ω) (P.prod P) P := measurePreserving_snd
  calc ∫⁻ ω, ‖d.count D (N ω)‖ₑ ^ k ∂P
      = ∫⁻ ω, ‖d.count D (N ω)‖ₑ ^ k ∂((P.prod P).map Prod.snd) := by rw [hsnd.map_eq]
    _ ≤ ∫⁻ w, ‖d.count D (N w.2)‖ₑ ^ k ∂P.prod P := lintegral_map_le _ hsnd.measurable.aemeasurable
    _ ≤ ∫⁻ w, Bad.indicator (fun w => ‖d.count D (N w.2)‖ₑ ^ k) w + Sm (X w) ^ k ∂P.prod P :=
        lintegral_mono_ae hoff
    _ = ∫⁻ w, Bad.indicator (fun w => ‖d.count D (N w.2)‖ₑ ^ k) w ∂P.prod P + ∫⁻ Y, Sm Y ^ k ∂μ := by
        rw [lintegral_add_right (g := fun w => Sm (X w) ^ k) _ (hSm.comp hX.measurable),hX.lintegral_comp hSm]
    _ ≤ _ := (add_le_add hbad hgood).trans (le_of_eq (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        change ENNReal.ofReal (L*d.n^ε+U*d.n^ε) = _
        exact congrArg ENNReal.ofReal (add_mul L U (d.n^ε)).symm))

end TetrominoDeposition.Sh.Upright.Cuts.B2
