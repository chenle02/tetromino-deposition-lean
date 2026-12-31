/-
Le Chen. The first part of L:mix-cuts and the supply. Off rare events
each counted pair has the evidence of the conditional count at half of the dyadic radii in
[n^(e/2), n^e] and passes one of the tests there. So the number of pairs is at most a sum over
the centres of the grids, whose moments are bounded for all fractions together. Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.NearCuts.Count

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Mix.NearCuts

open Ages (Diagram)
open Shells Shells.Count Exchange Exchange.Moments Exchange.Early
open Shells.Variables (Scales indices radius)
open Cell (AxisZ)
open Graphical (Time)

open scoped Classical in
/-- The centres which count, in sticky and in physical time. -/
lemma passed_place {α : ℝ} (hα : 0 < α) (E G : Centre → Set AxisZ) (Z : Finset Centre) (Y : AxisZ) :
    passed (fun z => E (z.1/α,z.2)) (fun z => G (z.1/α,z.2)) Z Y =
      passed E G (Z.image fun z => (z.1/α,z.2)) Y := by
  have hi : Function.Injective fun z : Centre => ((z.1/α,z.2) : Centre) := by
    intro z z' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext ((div_left_inj₀ hα.ne').mp h1) h2
  unfold passed
  rw [Finset.filter_image,Finset.card_image_of_injective _ hi]

/-- A scale function can be taken at least one at all ages. -/
lemma scale_pos {S : Type*} [MeasurableSpace S] (X : Diagram S) {t : ℝ} {A : ℝ → ℝ}
    (h : ScaleFrom X t A) : ∃ A', ScaleFrom X t A' ∧ ∀ r, 1 ≤ A' r := by
  classical
  refine ⟨fun r => if t ≤ r then A r else 1,fun r hr => ?_,fun r => ?_⟩
  · change IsScale X r (if t ≤ r then A r else 1)
    rw [ite_eq_left hr]; exact h r hr
  · change 1 ≤ if t ≤ r then A r else 1
    by_cases hr : t ≤ r
    · rw [ite_eq_left hr]; exact (h r hr).1
    · rw [ite_eq_right hr]

/-- The weighted sum over the grids has moments below any power. -/
lemma grid_moment {μ : Measure AxisZ} {I : Finset ℕ} {W : ℕ → ℝ} {f : ℕ → AxisZ → ℝ≥0∞}
    {n e ε : ℝ} {k : ℕ} {K : ℝ≥0∞} (hf : ∀ j ∈ I, Measurable (f j)) (hk : 0 < k) (n1 : 1 ≤ n)
    (hK : K < ∞) (he : (3*k+1)*e ≤ ε) (hI : (I.card:ℝ) ≤ n^e) (hW1 : ∀ j ∈ I, 1 ≤ W j)
    (hW : ∀ j ∈ I, W j ≤ radius j) (hr : ∀ j ∈ I, radius j ≤ n^e)
    (hm : ∀ j ∈ I, ∫⁻ Y, f j Y ^ k ∂μ ≤ K) :
    ∫⁻ Y, (∑ j ∈ I, ((2^j*⌈W j⌉.toNat:ℕ):ℝ≥0∞)*f j Y)^k ∂μ ≤
      ENNReal.ofReal (2^k*(K.toReal+1)*n^ε) := by
  have n0 : 0 < n := by linarith
  have h := good_sum (μ := μ) (I := I) (w := fun j => 2^j*⌈W j⌉.toNat) (f := f) hf hk
    (a := n^e) (b := 2*n^(2*e)) (by positivity) (by positivity) (K := K) hI (fun j hj => ?_) hm
  · refine h.trans ?_
    have h5 : (n^e)^(k+1)*(2*n^(2*e))^k = 2^k*n^((3*k+1)*e) := by
      rw [mul_pow,← Real.rpow_mul_natCast n0.le,← Real.rpow_mul_natCast n0.le,mul_left_comm,
        ← Real.rpow_add n0]
      congr 2; push_cast; ring
    rw [h5,← ENNReal.ofReal_toReal hK.ne,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    calc _ ≤ 2^k*n^ε*(K.toReal+1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le n1 he) (by positivity)) (by linarith)
            ENNReal.toReal_nonneg (by positivity)
      _ = _ := by ring
  · have e4 := hW1 j hj
    have hrp : (0:ℝ) < radius j := by rw [radius]; positivity
    have e1 : ((⌈W j⌉.toNat:ℕ):ℤ) = ⌈W j⌉ :=
      Int.toNat_of_nonneg (Int.ceil_nonneg (by linarith))
    have e2 : ((⌈W j⌉.toNat:ℕ):ℝ) = (⌈W j⌉:ℝ) := by exact_mod_cast e1
    have e3 := Int.ceil_lt_add_one (W j)
    have c3 := hW j hj
    have c4 := hr j hj
    push_cast
    rw [e2]
    calc (2:ℝ)^j*(⌈W j⌉:ℝ) ≤ radius j*(2*radius j) :=
          mul_le_mul_of_nonneg_left (by linarith) hrp.le
      _ ≤ n^e*(2*n^e) := by gcongr
      _ = _ := by rw [two_mul e,Real.rpow_add n0]; ring

/-- Four rare events together. -/
lemma four_rare {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E₁ E₂ E₃ E₄ : Set Ω}
    {x c y : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hy : (3+c)*x ≤ y) (h1 : P E₁ ≤ ENNReal.ofReal x)
    (h2 : P E₂ ≤ ENNReal.ofReal x) (h3 : P E₃ ≤ ENNReal.ofReal (1*x))
    (h4 : P E₄ ≤ ENNReal.ofReal (c*x)) :
    P ((E₁ ∪ E₂) ∪ (E₃ ∪ E₄)) ≤ ENNReal.ofReal y := by
  refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
    (add_le_add h1 h2)) ((measure_union_le _ _).trans (add_le_add h3 h4))).trans ?_)
  rw [← ENNReal.ofReal_add hx hx,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The moment of a count from its bound off a rare event of the doubled clocks. -/
lemma off_moment {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {μ : Measure AxisZ} {Φ : S × S → AxisZ} (hΦ : MeasurePreserving Φ (P.prod P) μ)
    {Z : S → ℝ≥0∞} (hZ : Measurable Z) {f : AxisZ → ℝ≥0∞} {k : ℕ}
    (hf : Measurable fun Y => f Y ^ k) {Bad : Set (S × S)} {c : ℝ≥0∞}
    (hbad : ∫⁻ w in toMeasurable (P.prod P) Bad, Z w.2 ^ k ∂P.prod P ≤ 1)
    (hoff : ∀ᵐ w ∂P.prod P, w ∉ Bad → Z w.2 ≤ f (Φ w)) (hgood : ∫⁻ Y, f Y ^ k ∂μ ≤ c) :
    ∫⁻ ω, Z ω ^ k ∂P ≤ 1 + c := by
  have hsnd : MeasurePreserving (Prod.snd : S × S → S) (P.prod P) P := measurePreserving_snd
  have hms := measurableSet_toMeasurable (P.prod P) Bad
  rw [← hsnd.lintegral_comp (hZ.pow_const k),← lintegral_add_compl _ hms]
  refine add_le_add hbad ?_
  calc _ ≤ ∫⁻ w in (toMeasurable (P.prod P) Bad)ᶜ, f (Φ w) ^ k ∂P.prod P := by
        refine lintegral_mono_ae ((ae_restrict_iff' hms.compl).mpr ?_)
        filter_upwards [hoff] with w hw hwB
        exact pow_le_pow_left (hw fun h => hwB (subset_toMeasurable _ _ h)) k
    _ ≤ ∫⁻ w, f (Φ w) ^ k ∂P.prod P := setLIntegral_le_lintegral _ _
    _ = ∫⁻ Y, f Y ^ k ∂μ := hΦ.lintegral_comp hf
    _ ≤ _ := hgood

lemma pow_le_add {z : ℝ≥0∞} {p : ℝ} {k : ℕ} (hp : 0 ≤ p) (hk : p ≤ k) : z ^ p ≤ 1 + z ^ k := by
  rcases le_total z 1 with h | h
  · exact (ENNReal.rpow_le_one h hp).trans le_self_add
  · rw [← ENNReal.rpow_natCast]
    exact (ENNReal.rpow_le_rpow_of_exponent_le h hk).trans le_add_self

/-- The norm of order p from a moment of a larger integer order. -/
lemma size_of_moment {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {Z : S → ℝ≥0∞} {p c x : ℝ} {k : ℕ} (hp : 1 ≤ p) (hk : p ≤ k) (hc : 0 ≤ c) (hx : 1 ≤ x)
    (h : ∫⁻ ω, Z ω ^ k ∂P ≤ 1 + ENNReal.ofReal (c*x)) :
    lpSize P p Z ≤ ENNReal.ofReal ((2+c)*x) := by
  refine lpSize_le hp (by positivity) ?_
  calc ∫⁻ ω, Z ω ^ p ∂P ≤ ∫⁻ ω, 1 + Z ω ^ k ∂P :=
        lintegral_mono fun ω => pow_le_add (by linarith) hk
    _ = 1 + ∫⁻ ω, Z ω ^ k ∂P := by
        rw [lintegral_add_left measurable_const,lintegral_one,measure_univ]
    _ ≤ 1 + (1 + ENNReal.ofReal (c*x)) := by gcongr
    _ = ENNReal.ofReal (1 + (1 + c*x)) := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity),
          ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : 1 + (1 + c*x) ≤ (2+c)*x := by linarith
        have h4 : 0 ≤ c*x := by positivity
        exact h3.trans (Real.self_le_rpow_of_one_le (by linarith) hp)

/-- **L:mix-cuts**, first part. -/
theorem count_moments (hs : UniformScale.{v}) (hS : UniformShell.{v}) (hN : UniformShellCount.{v})
    (hR : UniformGoodRadius.{v}) (hM : UniformMeetingCount.{v}) {a b R t₀ : ℝ}
    (hr : PowerRatioWith.{v} a b R t₀) {C₀ : ℝ} (hC : 2 ≤ C₀) {p ε : ℝ} (hp : 1 ≤ p)
    (hε : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ ∀ c₀ D : ℝ, 0 < c₀ → 1 ≤ D →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ForLists.{v} C₀ c₀ (gapPower a b / 4) n₀ fun _ _ X _ n s =>
        lpSize X.law p (s.count D) ≤ ENNReal.ofReal (K * (n : ℝ) ^ ε) := by
  obtain ⟨hη,-,-⟩ := gap_pos hr
  set k := ⌈p⌉₊ with hkd
  have hpk : p ≤ k := Nat.le_ceil p
  have hk1 : (1 : ℝ) ≤ k := hp.trans hpk
  have hk : 0 < k := by exact_mod_cast (zero_lt_one.trans_le hk1)
  set e : ℝ := min (1/8) (ε/(4*k)) with hed
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1/8 := min_le_left _ _
  have he2 : (3*k+1)*e ≤ ε := by
    have h1 : e*(4*k) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  set J : ℝ := rarePower C₀ k 0 + 1 with hJd
  have hJ : 0 < J := by linarith [rarePower_pos (C₀ := C₀) (by linarith) hk1 le_rfl]
  obtain ⟨t₁,ht₁,hsc,ho⟩ := near_origin hS hN hR (ξ := e/2) (e := e) (P := C₀ + 1)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨L₁,L₂,L₃,n₁,p1,p2,p3,hn₁,ho⟩ := ho (J + (2 * C₀ + 1)) (by linarith)
  set M := ⌈(J + (2 * C₀ + 1))/(e-e/2)⌉₊ with hMd
  obtain ⟨G,hM⟩ := hM (10+L₁+L₂+L₃+2) (by linarith) k hk ((1/2)^(2*(M+1))) (by positivity)
  obtain ⟨K,r₀,hK,-,hM⟩ := hM 4
  obtain ⟨B,hB,hmom⟩ := count_moment.{v} (q := 2 * (k : ℝ)) (by linarith)
  refine ⟨2+2^k*(K.toReal+1),by
    have : 0 ≤ (2:ℝ)^k*(K.toReal+1) := by positivity
    linarith,fun c₀ D hc hD => lists_of_ev ?_⟩
  filter_upwards [caps_room hs (C₀ := C₀) (D := D) (ξ := e/2) (max r₀ t₁) (by linarith)
    (by linarith) (by linarith),starts_room hs hr (C₀ := C₀) (by linarith),exp_room J,
    early_count hs hS hN hR hr hC (ε := 1/2) (J := J) (D := D) (by norm_num) hJ hc hD,
    rare_of_moment (C₀ := C₀) (p := k) (J := 0) hk1 hB,
    const_power 30 (show 0 < 1/2-e by linarith),const_power (3+2^M) one_pos,
    eventually_ge_atTop (max ⌈n₁⌉₊ 250)] with n hcap hroom hexp hearly hrare h30 hM2 hn
  intro S _ X hor good hG h1 h2 A hA g hg l hl
  have hnn : n₁ ≤ n := (Nat.le_ceil n₁).trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have n250 : (250 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have n1 : (1 : ℝ) ≤ n := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  have hα := X.pos
  have hT1 : 1 ≤ X.α * hor n := n1.trans h1
  have h0 : 0 ≤ hor n := (pos_of_mul_pos_right (by linarith) hα.le).le
  have hst : StartsIn (X.α * hor n) l :=
    lists_start hl ((hroom S X A hA g hg).trans h1) (by linarith)
  have hearly := hearly S X hor good hG h1 h2 A hA g
    ⟨hg.1,hg.2.trans (le_min le_rfl (by linarith))⟩ l hl
  have hmom := hmom X hor good hG n l D hT1 hst
  have hcm := count_meas X hG h0 l D
  set s := (stickyFamily X hor good).sample n l with hsd
  -- a scale function which is positive everywhere
  obtain ⟨A₁,hA₁⟩ := hsc S X
  obtain ⟨A',hA',hpos⟩ := scale_pos X hA₁
  set T : Time := (hor n).toNNReal with hTd
  have hTe : (T : ℝ) = hor n := Real.coe_toNNReal _ h0
  set N := X.α * hor n with hNd
  have hTN : (T : ℝ) = N / X.α := by rw [hTe,hNd,mul_div_cancel_left₀ _ hα.ne']
  have hNP : 63 * N ≤ (n : ℝ) ^ (C₀ + 1) := by
    rw [Real.rpow_add n0,Real.rpow_one]
    nlinarith
  set I := indices (e/2) e (n : ℝ) with hI
  set O := pairBox ((n : ℝ) ^ (1/2 : ℝ)) N (62 * N) with hOd
  have hOc : (O.card : ℝ) ≤ (n : ℝ) ^ (2 * C₀ + 1) :=
    box_card n250 hT1 h2 (by positivity) (by linarith) le_rfl
  let W (j : ℕ) : ℝ := A' (radius j) ^ 2
  have hW1 (j : ℕ) : 1 ≤ W j := one_le_pow₀ (hpos _)
  have hW (j : ℕ) : 0 < W j := zero_lt_one.trans_le (hW1 j)
  have hrp (j : ℕ) : (0:ℝ) < radius j := by rw [radius]; positivity
  have hfit (j : ℕ) (hj : j ∈ I) := hcap N h1 h2 _ (index_radius n1 he.le hj).1
  have htest (j : ℕ) (hj : j ∈ I) := hM S X (radius j) (A' (radius j))
    ((le_max_left _ _).trans (hfit j hj).1) (hA' _ ((le_max_right _ _).trans (hfit j hj).1))
  -- the evidence and its moments
  have hreach : ∀ᵐ w ∂X.law.prod X.law, Count.Reached T (film X w) (lists l).rewards := by
    filter_upwards [LineInput.stored_pair X.clocks] with w hw
    rintro (_ | _)
    · exact list_attained hw.1 hw.2 (cuttingPlanarity _ hw.1).1 T.2 ⟨0,l.nonempty⟩ _ _
    · exact list_attained hw.1 hw.2 (cuttingPlanarity _ hw.1).1 T.2 ⟨0,(single l).nonempty⟩ _ _
  have hprob := film_prob X
  have hlaw : Diameter.ClockLaw (filmLaw X) :=
    clockLawSupply.{v} axisShift.{v} X.α S X.law X.N X.B X.clocks
  have hEv (j : ℕ) : ∃ Ev : Centre → Set AxisZ, (∀ z, MeasurableSet (Ev z)) ∧ (j ∈ I →
      (∀ z Y, RegularAxis Y → (Y ∈ Ev z ↔ Evidence (rawSpeed X) T (radius j / X.α)
        (A' (radius j) / X.d) (W j) (10+L₁+L₂+L₃+2) z Y (lists l).rewards)) ∧
      ∀ Z : Finset Centre, Packed T (radius j / X.α) (W j) 4 (Subtype.val : ↥Z → Centre) →
        ∫⁻ Y, passed Ev (G S X (radius j)) Z Y ^ k ∂filmLaw X ≤ K) := by
    by_cases hj : j ∈ I
    · obtain ⟨hG1,hU⟩ := htest j hj
      obtain ⟨Ev,g1,g2,g3⟩ := scale_moment (fun z => (hG1 z).1) hU T (lists l) hreach
      exact ⟨Ev,g1,fun _ => ⟨g2,g3⟩⟩
    · exact ⟨fun _ => ∅,fun _ => MeasurableSet.empty,fun h => absurd h hj⟩
  choose Ev hEm hEv using hEv
  -- the rare events
  obtain ⟨Φ,hΦ,hΦa⟩ := shifted X.clocks T
  rw [← film_law] at hΦ
  choose H hHm hH using fun q : ℤ × ℤ => metIn_reads T (stickySlack X.α hor n D)
    (stickySites X.α hor n D) ((X.α : ℝ)⁻¹ * q.1) ((X.α : ℝ)⁻¹ * (q.1 + 1)) q.2 (lists l)
  let ce (j : ℕ) (q : ℤ × ℤ) : Centre := place X.α (radius j) (W j) q.1 q.2
  let F₁ (q : ℤ × ℤ) : Set AxisZ := H q ∩ {Y | Few I ((I.card+1)/2) fun j => Y ∈ Ev j (ce j q)}
  let F₂ (q : ℤ × ℤ) : Set AxisZ := {Y | ∃ U : Finset ↥I, (I.card+1)/2 ≤ U.card ∧
    ∀ j ∈ U, Y ∉ G S X (radius j.val) (ce j.val q)}
  have hbig (j : ℕ) (hj : j ∈ I) {q : ℤ × ℤ} (hq : q ∈ O) : 30 * radius j ≤ q.1 := by
    obtain ⟨⟨q0,-⟩,-⟩ := mem_pairBox.mp hq
    refine le_trans ?_ q0
    calc 30 * radius j ≤ (n : ℝ) ^ (1/2-e) * (n : ℝ) ^ e :=
          mul_le_mul h30 (index_radius n1 he.le hj).2 (hrp j).le (by positivity)
      _ = _ := by rw [← Real.rpow_add n0]; congr 1; ring
  have hF₁ (q : ℤ × ℤ) (hq : q ∈ O) :
      filmLaw X (F₁ q) ≤ ENNReal.ofReal (1 * (n : ℝ) ^ (-(J + (2 * C₀ + 1)))) := by
    rw [one_mul]
    obtain ⟨⟨q0,q1⟩,q2⟩ := mem_pairBox.mp hq
    refine ho S X A' hA' n hnn ((q.1 : ℝ) / X.α) q.2 (F₁ q)
      ((hHm q).inter (few_reads I _ fun j _ => hEm j _)) fun Y' hY' hreg Y hrel => ?_
    have hm := (hH q Y' hreg).mp hY'.1
    rw [inv_mul_eq_div] at hm
    refine few_mono (fun j hj hnear => ?_) hY'.2
    refine ((hEv j hj).1 _ Y' hreg).mpr ?_
    obtain ⟨c1,-,c2⟩ := hfit j hj
    obtain ⟨c3,-⟩ := c2 S X _ (hA' _ ((le_max_right _ _).trans c1))
    have c4 := hpos (radius j)
    obtain ⟨z1,z2⟩ := place_time hα (hrp j) (W j) q.1 q.2
    refine evidence_at hnear hrel hm (cell_short X (one_le_pow₀ one_le_two) q.1)
      (div_pos (hrp j) hα) (hW j) (div_pos (by linarith) (CutWitness.root_pos X)) (by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hbig j hj hq) hα.le)
      (by rw [hTN]; exact div_le_div_of_nonneg_right (by linarith) hα.le)
      (sites_range hst hNP q2) (slack_le X c3) (c3.trans ?_) p1 (by linarith) (by linarith)
      (by linarith) z1 z2 (place_site (hW1 j) q.1 q.2)
    change _ ≤ A' (radius j) ^ 2
    nlinarith
  have hF₂ (q : ℤ × ℤ) (_hq : q ∈ O) :
      filmLaw X (F₂ q) ≤ ENNReal.ofReal (2^M * (n : ℝ) ^ (-(J + (2 * C₀ + 1)))) :=
    (place_rare hα hlaw (W := W) (G := fun j => G S X (radius j)) (J := I)
      (fun j hj => (htest j hj).1) q.1 q.2 ((I.card+1)/2)).trans
        (tests_small n1 (by linarith) (by linarith) M (Nat.le_ceil _))
  let E₁ : Set S := {ω | ∃ q : ℤ × ℤ, (q, ω) ∈ s.counted D ∧ (q.1 : ℝ) ≤ (n : ℝ) ^ (1 - 1/2 : ℝ)}
  let E₂ : Set S := {ω | 31 * (N + N) < PriceSample.reachVal (X.N ω) (X.B ω) T (hor n) l}
  let Bad : Set (S × S) := ({w | w.2 ∈ E₁} ∪ {w | w.2 ∈ E₂}) ∪
    ((⋃ q ∈ O, Φ ⁻¹' F₁ q) ∪ ⋃ q ∈ O, Φ ⁻¹' F₂ q)
  have hBad : (X.law.prod X.law) Bad ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (-rarePower C₀ k 0)) := by
    have g1 : (X.law.prod X.law) {w | w.2 ∈ E₁} ≤ ENNReal.ofReal ((n : ℝ) ^ (-J)) := by
      rw [second_le]; exact hearly
    have g2 : (X.law.prod X.law) {w | w.2 ∈ E₂} ≤ ENNReal.ofReal ((n : ℝ) ^ (-J)) := by
      rw [second_le]
      exact (reach_tail X hT1 hst (by linarith)).trans (ENNReal.ofReal_le_ofReal
        (le_trans (by gcongr 300 * Real.exp ?_; linarith) hexp))
    have g3 := union_rare hΦ O F₁ n0 hOc hF₁
    have g4 := union_rare hΦ O F₂ n0 hOc hF₂
    have e1 : (n : ℝ) ^ (-rarePower C₀ k 0) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-J) := by
      rw [← Real.rpow_add n0]; congr 1; rw [hJd]; ring
    have e2 : 0 < (n : ℝ) ^ (-J) := by positivity
    refine four_rare e2.le (by positivity) ?_ g1 g2 g3 g4
    rw [e1]
    have e3 := mul_le_mul_of_nonneg_right hM2 e2.le
    have e4 := mul_pos (Real.rpow_pos_of_pos n0 1) e2
    linarith
  -- the sum over the grids
  let Sc : Scales := ⟨A',1,1,1,1⟩
  let sc (z : Centre) : Centre := (z.1 / X.α,z.2)
  let Sm (Y : AxisZ) : ℝ≥0∞ := ∑ j ∈ I, ((2^j*⌈W j⌉.toNat:ℕ):ℝ≥0∞)*
    passed (fun z => Ev j (sc z)) (fun z => G S X (radius j) (sc z)) (gridOf Sc O j) Y
  have hoff : ∀ᵐ w ∂X.law.prod X.law, w ∉ Bad → s.count D w.2 ≤ Sm (Φ w) := by
    filter_upwards [hΦa] with w hw hwB
    simp only [Bad,mem_union,not_or,mem_iUnion,not_exists] at hwB
    obtain ⟨⟨b1,b2⟩,b3,b4⟩ := hwB
    have hqO {q : ℤ × ℤ} (hq : (q,w.2) ∈ s.counted D) : q ∈ O := by
      obtain ⟨hg0,hc0⟩ := (counted_iff X h0).1 hq
      have g1 := hG.2.2.1 _ hg0
      have g2 := site_reached g1 hc0
      rw [hTe] at g2
      have g3 : PriceSample.reachVal (X.N w.2) (X.B w.2) T (hor n) l ≤ 31 * (N + N) := not_lt.1 b2
      have g4 : ¬ (q.1:ℝ) ≤ (n:ℝ)^(1-1/2:ℝ) := fun h => b1 ⟨q,hq,h⟩
      have g5 := (cell_time (inv_pos.2 hα) hc0).2
      rw [hTN,inv_mul_eq_div,div_le_div_iff_of_pos_right hα] at g5
      rw [show (1-1/2:ℝ) = 1/2 by norm_num] at g4
      exact mem_pairBox.mpr ⟨⟨(not_le.mp g4).le,g5⟩,by linarith⟩
    refine count_grid (S := Sc) (T := {q | (q,w.2) ∈ s.counted D}) (fun j => hW j)
      (E := fun j z => Ev j (sc z)) (G := fun j z => G S X (radius j) (sc z))
      (fun q hq => hqO hq) (fun q hq hfew => ?_) (fun q hq hfail => b4 q (hqO hq) hfail)
    obtain ⟨hg0,hc0⟩ := (counted_iff X h0).1 hq
    exact b3 q (hqO hq) ⟨(hH q _ hw.1).mpr
      (counted_in (hG.2.2.1 _ hg0) hw.2.1 hw.2.2 hc0),hfew⟩
  have hpm (j : ℕ) (hj : j ∈ I) : Measurable
      (passed (fun z => Ev j (sc z)) (fun z => G S X (radius j) (sc z)) (gridOf Sc O j)) :=
    passed_meas (fun z => hEm j _) (fun z => ((htest j hj).1 _).1) _
  have hSm : Measurable fun Y => Sm Y ^ k :=
    (Finset.measurable_fun_sum _ fun j hj => (hpm j hj).const_mul _).pow_const k
  have hgood : ∫⁻ Y, Sm Y ^ k ∂filmLaw X ≤ ENNReal.ofReal (2^k*(K.toReal+1)*(n:ℝ)^ε) := by
    refine grid_moment (W := W) hpm hk n1 hK he2 (card_upper n1 he.le) (fun j _ => hW1 j)
      (fun j hj => ?_) (fun j hj => (index_radius n1 he.le hj).2) (fun j hj => ?_)
    · obtain ⟨c1,-,c2⟩ := hfit j hj
      exact (c2 S X _ (hA' _ ((le_max_right _ _).trans c1))).2
    · simp only [sc,passed_place hα]
      refine (hEv j hj).2 _ ?_
      rw [hTN]
      refine place_packed hα (hrp j) (hW j) _ fun z hz => ?_
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨q.1,q.2,rfl,hbig j hj hq,(mem_pairBox.mp hq).1.2⟩
  -- the moment of order k
  have hsnd : MeasurePreserving (Prod.snd : S × S → S) (X.law.prod X.law) X.law :=
    measurePreserving_snd
  have hZ : Measurable fun w : S × S => s.count D w.2 := hcm.comp measurable_snd
  have hbad : ∫⁻ w in toMeasurable (X.law.prod X.law) Bad, s.count D w.2 ^ k ∂X.law.prod X.law ≤
      1 := by
    have h := hrare (X.law.prod X.law) (fun w => s.count D w.2) N hZ (by linarith) h2 (by
      rw [hsnd.lintegral_comp (f := fun ω => s.count D ω ^ (2 * (k : ℝ))) (hcm.pow_const _)]
      exact hmom) _ (by rw [measure_toMeasurable]; exact hBad)
    simpa using h
  exact size_of_moment hp hpk (by positivity) (Real.one_le_rpow n1 hε.le)
    (off_moment hΦ hcm hSm hbad hoff hgood)

/-- L:mix-cuts from its inputs. The range of near winners (C6) is not used: the early times follow
from the good radii alone. -/
theorem cutCountSupply : CutCountSupply.{v} := by
  intro hs _ hS hN hR hM a b R t₀ hr C₀ hC
  refine ⟨fun p ε hp hε => count_moments hs hS hN hR hM hr hC hp hε,fun ε J c₀ D hε hJ hc hD => ?_⟩
  refine lists_of_ev ?_
  filter_upwards [early_count hs hS hN hR hr hC hε hJ hc hD] with n hn
  intro S _ X hor good hG h1 h2 A hA g hg l hl
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hn S X hor good hG h1 h2 A hA g hg l hl)

end TetrominoDeposition.Mix.NearCuts
