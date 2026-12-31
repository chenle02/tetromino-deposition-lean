/-
Le Chen. Second output. All moments of the number of counted pairs are smaller than every
positive power. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CutsShift
public import TetrominoDeposition.Exchange.CutsRare

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Classical

namespace TetrominoDeposition.Exchange.Moments

open Shells Shells.Count PriceSample Early Sizes
open Shells.Variables (Scales indices radius)
open Cell (AxisZ)
open Graphical (Counts Time)

/-- The integer moments of the count. -/
theorem integer_moments.{u} {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits} (hN : MarkedClocks α P N B)
    {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v)
    (hO : Diameter.Ordinary (P.prod P)
      (Prod.map (Cell.stored N B) (Cell.stored N B)) S (v 0))
    (hV : ∀ d e p : ℝ, 0 < d → d < e → e < p →
      Variables.Conclusion P (Cell.stored N B) S (v 0) d e p)
    (hE : Count.Estimate.{u} (P.prod P) (Prod.map (Cell.stored N B) (Cell.stored N B))
      ((P.map (Cell.stored N B)).prod (P.map (Cell.stored N B))) S (v 0))
    {ζ g η : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1/2) (hη : 0 < η) (ha : η ≤ S.a) (hb : η ≤ 1-2*S.b)
    (hg : g ≤ η/4) {good : Set Ω} (hG : GoodSet P N B ζ good) {D ε : ℝ} (hD : 1 ≤ D)
    (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ (priceFamily N B α (fun n => S.W n) ζ g good).Uniformly fun n s =>
      ∫⁻ ω, s.count D ω ^ k ∂P ≤ ENNReal.ofReal (C*(n:ℝ)^ε) := by
  have hst := Cell.stored_meas hN
  have hQ : IsProbabilityMeasure (P.map (Cell.stored N B)) :=
    (Measure.isProbabilityMeasure_map_iff hst.aemeasurable).mpr inferInstance
  have hf : MeasurePreserving (Cell.stored N B) P (P.map (Cell.stored N B)) := ⟨hst,rfl⟩
  set μ := (P.map (Cell.stored N B)).prod (P.map (Cell.stored N B)) with hμ
  have hlaw : Diameter.ClockLaw μ := by
    have h := clockLawSupply.{u} axisShift.{u} α Ω P N B hN
    have h' := (hf.prod hf).map_eq
    rw [hμ,← h']
    exact h
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  set J : ℝ := 3*k with hJ
  have hJ0 : 0 < J := by positivity
  set e : ℝ := min (1/8) (ε/(4*k)) with hed
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1/8 := min_le_left _ _
  have he2 : (3*k+1)*e ≤ ε := by
    have h1 : e*(4*k) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h2 : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  obtain ⟨c,Cs,hc,hCs,hT⟩ := sizeTails (P := P) (B := B) hN.1 α hS hζ hη hb hg good
  obtain ⟨C,A,hC,hA,hR⟩ := origin_rare hN he.le
    (hV (e/2) e 4 (by linarith) (by linarith) (by linarith)) (J := J+4) (by linarith)
  set M := ⌈(J+4)/(e-e/2)⌉₊ with hM
  obtain ⟨G,hGr⟩ := hE C hC k hk ((1/2)^(2*(M+1))) (by positivity)
  obtain ⟨K,hK,hGr⟩ := hGr 4
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp hGr
  obtain ⟨Cw,hCw,hw⟩ := weight_upper (d := e/2) (e := e) hS
  obtain ⟨C₁,hC₁,hEa⟩ := earlyCount (P := P) α hS hO hζ hζ' hη ha hb hg hG D (1/2) J hD
    (by norm_num) (by change g ≤ _; linarith) hJ0
  obtain ⟨K₂,hK₂,hra⟩ := rare_moment hc hCs (B := 4) (by norm_num) k
  refine ⟨K₂*(C₁+Cs+A+2^M+1)+Cw^k*(K.toReal+1),by positivity,?_⟩
  filter_upwards [sized (D := D) (J := J) hS hζ hζ' he he1 hCs hc,hT,hEa,
    list_width hS hη hb hg,tendsto_natCast_atTop_atTop.eventually hR,
    ((tendsto_rpow_atTop (half_pos he)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop r₀]
    with n hs hT hEa hwid hR hr l hl
  have hT := hT l hl
  have hEa := hEa l hl
  have hn : (1:ℝ) ≤ n := hs.one
  have hn0 : (0:ℝ) < n := one_pos.trans_le hn
  let T : Time := ((n:ℝ)^(1+ζ)).toNNReal
  have hTe : (T:ℝ) = (n:ℝ)^(1+ζ) := Real.coe_toNNReal _ (by positivity)
  have hT1 : (1:ℝ) ≤ T := by rw [hTe]; exact hn.trans hs.hor.1
  obtain ⟨hj,hsi⟩ := list_sites (n := n) (W := S.W n) (g := g) hl
  have hj' : |(l.j:ℝ)| ≤ 2*n := hj.trans (by linarith)
  have hsi' (i) : |(l.site i:ℝ)| ≤ 2*n := (hsi i).trans (by linarith)
  set s := (priceFamily N B α (fun n => S.W n) ζ g good).sample n l with hsd
  set I := indices (e/2) e n with hI
  set O := pairBox ((n:ℝ)^(1/2:ℝ)) ((n:ℝ)^(1+ζ)) ((Cs+1)*(n:ℝ)^(1+ζ)) with hOd
  have hOc : (O.card:ℝ) ≤ (n:ℝ)^(4:ℝ) :=
    (pairBox_card (by positivity) (by positivity) (by positivity)).trans hs.card
  have hpl {q : ℤ × ℤ} (hq : q ∈ O) := placed_box hS hs he.le hj' hsi' hq
  -- the scales
  have hrad (j : ℕ) (hjI : j ∈ I) := hr₀ (radius j) (hr.trans (index_radius hn he.le hjI).1)
  have hrp (j : ℕ) : (0:ℝ) < radius j := by rw [radius]; positivity
  have hW (j : ℕ) : 0 < S.W (radius j) := pow_pos (hS.pos _ (hrp j)) 2
  have hreach : ∀ᵐ w ∂P.prod P,
      Reached T (Prod.map (Cell.stored N B) (Cell.stored N B) w) (lists l).rewards := by
    filter_upwards [LineInput.stored_pair hN] with w hw
    rintro (_ | _)
    · exact list_attained hw.1 hw.2 (cuttingPlanarity _ hw.1).1 T.2 ⟨0,l.nonempty⟩ _ _
    · exact list_attained hw.1 hw.2 (cuttingPlanarity _ hw.1).1 T.2 ⟨0,(single l).nonempty⟩ _ _
  have hEv (j : ℕ) : ∃ Ev : Centre → Set AxisZ, (∀ z, MeasurableSet (Ev z)) ∧ (j ∈ I →
      (∀ z X, RegularAxis X → (X ∈ Ev z ↔ Evidence (v 0) T (radius j) (S.B (radius j))
        (S.W (radius j)) C z X (lists l).rewards)) ∧
      ∀ Z : Finset Centre, Packed T (radius j) (S.W (radius j)) 4 (Subtype.val : ↥Z → Centre) →
        ∫⁻ X, passed Ev (G (radius j)) Z X ^ k ∂μ ≤ K) := by
    by_cases hjI : j ∈ I
    · obtain ⟨hG1,hU⟩ := hrad j hjI
      obtain ⟨Ev,h1,h2,h3⟩ := scale_moment (fun z => (hG1 z).1) hU T (lists l) hreach
      exact ⟨Ev,h1,fun _ => ⟨h2,h3⟩⟩
    · exact ⟨fun _ => ∅,fun _ => MeasurableSet.empty,fun h => absurd h hjI⟩
  choose Ev hEm hEv using hEv
  -- the rare events
  obtain ⟨X,hX,hXa⟩ := shifted hN T
  choose H hHm hH using fun q : ℤ × ℤ =>
    met_reads T (lg ζ n^D) (lg ζ n^D) q.1 q.2 (lists l)
  let ce (j : ℕ) (q : ℤ × ℤ) := centre (radius j) (S.W (radius j)) q.1 q.2
  let F₁ (q : ℤ × ℤ) : Set AxisZ := H q ∩ {Y | Few I ((I.card+1)/2) fun j => Y ∈ Ev j (ce j q)}
  let F₂ (q : ℤ × ℤ) : Set AxisZ := {Y | ∃ U : Finset ↥I, (I.card+1)/2 ≤ U.card ∧
    ∀ j ∈ U, Y ∉ G (radius j.val) (ce j.val q)}
  let E₁ : Set Ω := {ω | ∃ q : ℤ × ℤ, (q,ω) ∈ s.counted D ∧ (q.1:ℝ) ≤ (n:ℝ)^(1-1/2:ℝ)}
  let E₂ : Set Ω := {ω | Cs*(n:ℝ)^(1+ζ)+(n:ℝ)^(1+ζ) < s.reach ω+s.steps ω}
  let Bad : Set (Ω × Ω) := ({w | w.2 ∈ E₁} ∪ {w | w.2 ∈ E₂}) ∪
    ((⋃ q ∈ O, X ⁻¹' F₁ q) ∪ ⋃ q ∈ O, X ⁻¹' F₂ q)
  have hF₁ (q : ℤ × ℤ) (hq : q ∈ O) : μ (F₁ q) ≤ ENNReal.ofReal (A*(n:ℝ)^(-(J+4))) := by
    refine hR T (lg ζ n^D) (lg ζ n^D) q.1 q.2 (lists l) (by rw [hTe]; exact hpl hq) _
      ((hHm q).inter (few_reads I _ fun j _ => hEm j _)) fun Y hY hr => ⟨(hH q Y hr).mp hY.1,?_⟩
    refine lt_of_le_of_lt (Finset.card_le_card fun j hj => ?_) hY.2
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨h1,((hEv j h1).1 _ Y hr).mpr h2⟩
  have hF₂ (q : ℤ × ℤ) (_hq : q ∈ O) : μ (F₂ q) ≤ ENNReal.ofReal (2^M*(n:ℝ)^(-(J+4))) :=
    (failures_rare hlaw (W := S.W) (G := G) (J := I) (fun j hj => (hrad j hj).1) q.1 q.2
      ((I.card+1)/2)).trans (tests_small hn (by linarith) (by linarith) M (Nat.le_ceil _))
  have hBad : (P.prod P) Bad ≤ ENNReal.ofReal ((C₁+Cs+A+2^M)*(n:ℝ)^(-J)) := by
    have h1 : (P.prod P) {w | w.2 ∈ E₁} ≤ ENNReal.ofReal (C₁*(n:ℝ)^(-J)) := by
      rw [second_le]; exact hEa
    have h2 : (P.prod P) {w | w.2 ∈ E₂} ≤ ENNReal.ofReal (Cs*(n:ℝ)^(-J)) := by
      rw [second_le]
      exact (hT ((n:ℝ)^(1+ζ)) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs.tail hCs.le))
    have h3 := union_rare hX O F₁ hn0 hOc hF₁
    have h4 := union_rare hX O F₂ hn0 hOc hF₂
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
      (add_le_add h1 h2)) ((measure_union_le _ _).trans (add_le_add h3 h4))).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  -- the crude bound
  have hcr (ω : Ω) : s.count D ω ≤ ENNReal.ofReal (4*(n:ℝ)^(1+ζ)*(1+(s.reach ω+s.steps ω))) := by
    by_cases hω : ω ∈ good
    · have h := count_crude (b := B ω) (l := l) (D := D) (hG.2.2.1 ω hω) hT1
      have e1 : s.reach ω = reachVal (N ω) (B ω) T T l := by
        rw [hTe]; exact ite_eq_left hω
      have e2 : s.steps ω = stepsVal (N ω) (B ω) T T l := by
        rw [hTe]; exact ite_eq_left hω
      rw [e1,e2,← hTe]
      refine le_trans (measure_mono fun q hq => ?_) h
      change countedAt _ _ T T l D _ _
      rw [hTe]
      exact hq.2
    · have : {q : ℤ × ℤ | (q,ω) ∈ s.counted D} = ∅ := by
        ext q
        exact iff_of_false (fun h => hω h.1) (notMem_empty q)
      rw [Sample.count,this,measure_empty]
      exact zero_le
  let Sm (Y : AxisZ) : ℝ≥0∞ := ∑ j ∈ I, ((2^j*⌈S.W (radius j)⌉.toNat:ℕ):ℝ≥0∞)*
    passed (Ev j) (G (radius j)) (gridOf S O j) Y
  -- off the rare events
  have hoff : ∀ᵐ w ∂P.prod P, s.count D w.2 ^ k ≤
      Bad.indicator (fun w => s.count D w.2 ^ k) w + Sm (X w) ^ k := by
    filter_upwards [hXa] with w hw
    by_cases hwB : w ∈ Bad
    · rw [indicator_of_mem hwB]; exact le_self_add
    rw [indicator_of_notMem hwB,zero_add]
    simp only [Bad,mem_union,not_or,mem_iUnion,not_exists] at hwB
    obtain ⟨⟨b1,b2⟩,b3,b4⟩ := hwB
    refine pow_le_pow_left ?_ k
    have hq0 {q : ℤ × ℤ} (hq : (q,w.2) ∈ s.counted D) :
        w.2 ∈ good ∧ countedAt (N w.2) (B w.2) T T l D q.1 q.2 := by
      refine ⟨hq.1,?_⟩
      rw [hTe]
      exact hq.2
    have hqO {q : ℤ × ℤ} (hq : (q,w.2) ∈ s.counted D) : q ∈ O := by
      obtain ⟨hg0,hc0⟩ := hq0 hq
      have e1 : s.reach w.2 = reachVal (N w.2) (B w.2) T T l := by
        rw [hTe]; exact ite_eq_left hg0
      have e2 : s.steps w.2 = stepsVal (N w.2) (B w.2) T T l := by
        rw [hTe]; exact ite_eq_left hg0
      have h1 : ¬ (q.1:ℝ) ≤ (n:ℝ)^(1-1/2:ℝ) := fun h => b1 ⟨q,hq,h⟩
      have h2 : s.reach w.2+s.steps w.2 ≤ Cs*(n:ℝ)^(1+ζ)+(n:ℝ)^(1+ζ) := not_lt.mp b2
      have h3 := counted_reach (hG.2.2.1 _ hg0) hc0
      have h4 := (counted_time hc0).2
      have h5 : 0 ≤ stepsVal (N w.2) (B w.2) T T l := steps_nonneg
      rw [e1,e2] at h2
      rw [show (1-1/2:ℝ) = 1/2 by norm_num] at h1
      refine mem_pairBox.mpr ⟨⟨(not_le.mp h1).le,by rw [← hTe]; exact h4⟩,?_⟩
      linarith
    refine count_grid (T := {q | (q,w.2) ∈ s.counted D}) hW (fun q hq => hqO hq)
      (fun q hq hfew => ?_) (fun q hq hfail => b4 q (hqO hq) hfail)
    obtain ⟨hg0,hc0⟩ := hq0 hq
    refine b3 q (hqO hq) ⟨(hH q _ hw.1).mpr ?_,hfew⟩
    have hm := counted_met (hG.2.2.1 _ hg0) hw.2.1 hw.2.2 hc0
    rw [hTe] at hm ⊢
    exact hm
  -- the two integrals
  have hSm : Measurable fun Y => Sm Y ^ k :=
    (Finset.measurable_fun_sum _ fun j hj =>
      (passed_meas (hEm j) (fun z => ((hrad j hj).1 z).1) _).const_mul _).pow_const k
  have hgood : ∫⁻ Y, Sm Y ^ k ∂μ ≤ ENNReal.ofReal (Cw^k*(K.toReal+1)*(n:ℝ)^ε) := by
    have h := good_sum (μ := μ) (I := I) (w := fun j => 2^j*⌈S.W (radius j)⌉.toNat)
      (f := fun j => passed (Ev j) (G (radius j)) (gridOf S O j))
      (fun j hj => passed_meas (hEm j) (fun z => ((hrad j hj).1 z).1) _) hk
      (a := (n:ℝ)^e) (b := Cw*(n:ℝ)^(2*e)) (by positivity) (by positivity) (K := K)
      (card_upper hn he.le)
      (fun j hj => hw n j hn hs.start he.le hj (by
        have hr := (index_radius hn he.le hj).1
        have h0 : (0:ℝ) < (n:ℝ)^(e/2) := by positivity
        exact one_le_pow₀ (hs.slack.2.trans
          (hS.mono (mem_Ioi.mpr h0) (mem_Ioi.mpr (h0.trans_le hr)) hr))))
      (fun j hj => (hEv j hj).2 _ (grid_packed (hrp j) (hW j) _ fun z hz => by
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨⟨h1,h2⟩,-⟩ := mem_pairBox.mp hq
        refine ⟨q.1,q.2,rfl,?_,by rw [hTe]; exact h2⟩
        exact (mul_le_mul_of_nonneg_left (index_radius hn he.le hj).2 (by norm_num)).trans
          (hs.room.trans h1)))
    refine h.trans ?_
    have h5 : ((n:ℝ)^e)^(k+1)*(Cw*(n:ℝ)^(2*e))^k = Cw^k*(n:ℝ)^((3*k+1)*e) := by
      rw [mul_pow,← Real.rpow_mul_natCast hn0.le,← Real.rpow_mul_natCast hn0.le,mul_left_comm,
        ← Real.rpow_add hn0]
      congr 2; push_cast; ring
    rw [h5,← ENNReal.ofReal_toReal hK.ne,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    calc _ ≤ Cw^k*(n:ℝ)^ε*(K.toReal+1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn he2) (by positivity)) (by linarith)
            ENNReal.toReal_nonneg (by positivity)
      _ = _ := by ring
  have hbad : ∫⁻ w, Bad.indicator (fun w => s.count D w.2 ^ k) w ∂P.prod P ≤
      ENNReal.ofReal (K₂*(C₁+Cs+A+2^M+1)*(n:ℝ)^ε) := by
    refine (hra (P.prod P) Bad (fun w => s.count D w.2) (fun w => s.reach w.2+s.steps w.2)
      ((n:ℝ)^(1+ζ)) (hn.trans hs.hor.1) (fun w _ => hcr w.2) (fun y hy => ?_)).trans ?_
    · exact (second_le (P := P) {ω | Cs*(n:ℝ)^(1+ζ)+y < s.reach ω+s.steps ω}).trans_le (hT y hy)
    have h1 : ((n:ℝ)^(1+ζ))^(2*k) ≤ (n:ℝ)^J := by
      refine (pow_le_pow_left₀ (by positivity) hs.hor.2 _).trans (le_of_eq ?_)
      rw [← Real.rpow_mul_natCast hn0.le]
      congr 1; push_cast; rw [hJ]; ring
    calc _ ≤ ENNReal.ofReal (K₂*((n:ℝ)^(1+ζ))^(2*k))*(ENNReal.ofReal ((C₁+Cs+A+2^M)*(n:ℝ)^(-J))+
          ENNReal.ofReal ((n:ℝ)^(-J))) :=
          mul_le_mul_right (add_le_add hBad (ENNReal.ofReal_le_ofReal hs.tail)) _
      _ = ENNReal.ofReal (K₂*((n:ℝ)^(1+ζ))^(2*k)*((C₁+Cs+A+2^M+1)*(n:ℝ)^(-J))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ K₂*(n:ℝ)^J*((C₁+Cs+A+2^M+1)*(n:ℝ)^(-J)) := by gcongr
            _ = K₂*(C₁+Cs+A+2^M+1)*((n:ℝ)^J*(n:ℝ)^(-J)) := by ring
            _ = K₂*(C₁+Cs+A+2^M+1)*1 := by rw [← Real.rpow_add hn0]; simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_rpow hn hε.le) (by positivity)
  have hsnd : MeasurePreserving (Prod.snd : Ω × Ω → Ω) (P.prod P) P := measurePreserving_snd
  calc ∫⁻ ω, s.count D ω ^ k ∂P
      = ∫⁻ ω, s.count D ω ^ k ∂((P.prod P).map Prod.snd) := by rw [hsnd.map_eq]
    _ ≤ ∫⁻ w, s.count D w.2 ^ k ∂P.prod P := lintegral_map_le _ hsnd.measurable.aemeasurable
    _ ≤ ∫⁻ w, Bad.indicator (fun w => s.count D w.2 ^ k) w + Sm (X w) ^ k ∂P.prod P :=
        lintegral_mono_ae hoff
    _ = ∫⁻ w, Bad.indicator (fun w => s.count D w.2 ^ k) w ∂P.prod P + ∫⁻ Y, Sm Y ^ k ∂μ := by
        rw [lintegral_add_right (g := fun w => Sm (X w) ^ k) _ (hSm.comp hX.measurable),hX.lintegral_comp hSm]
    _ ≤ _ := (add_le_add hbad hgood).trans (le_of_eq (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring))

end TetrominoDeposition.Exchange.Moments
