/-
Le Chen. Proof: L:mix-cut-mass (E:mix-66) from the witnesses at a cut
(D2) and the count of near encounters (L:mix-cuts). Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearCuts.Room

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Mix.NearCuts

open Ages (Diagram)
open Exchange

/-! ### One size -/

/-- `ForLists` at one size. -/
def AtLists.{v} (C₀ c₀ G : ℝ) (n : ℕ)
    (Q : ∀ (S : Type v) [MeasurableSpace S], Diagram S → PFamily S → ℕ → Sample S → Prop) :
    Prop :=
  ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ) (good : Set S),
    GoodSetP X.law X.N X.B hor good → (n : ℝ) ≤ X.α * hor n → X.α * hor n ≤ (n : ℝ) ^ C₀ →
      ∀ A : ℝ, IsScale X n A → ∀ g ∈ Icc 0 G, ∀ l : Ordered.Offers,
        CutLists C₀ c₀ n (A ^ 2) g l →
          Q S X (stickyFamily X hor good) n ((stickyFamily X hor good).sample n l)

variable {C₀ c₀ G : ℝ}

lemma lists_of_ev.{v}
    {Q : ∀ (S : Type v) [MeasurableSpace S], Diagram S → PFamily S → ℕ → Sample S → Prop}
    (h : ∀ᶠ n : ℕ in atTop, AtLists.{v} C₀ c₀ G n Q) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ForLists.{v} C₀ c₀ G n₀ Q := by
  obtain ⟨n₀,h⟩ := eventually_atTop.1 h
  exact ⟨max n₀ 1,le_max_right _ _,fun S _ X hor good hG n hn =>
    h n ((le_max_left _ _).trans hn) S X hor good hG⟩

lemma ev_of_lists.{v}
    {Q : ∀ (S : Type v) [MeasurableSpace S], Diagram S → PFamily S → ℕ → Sample S → Prop}
    (h : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ForLists.{v} C₀ c₀ G n₀ Q) :
    ∀ᶠ n : ℕ in atTop, AtLists.{v} C₀ c₀ G n Q := by
  obtain ⟨n₀,-,h⟩ := h
  filter_upwards [eventually_ge_atTop n₀] with n hn S _ X hor good hG
  exact h S X hor good hG n hn

section OneDiagram

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {hor : ℕ → ℝ} {good : Set S}

/-- The exceptional event of `CutWitness`. -/
def wrong (hor : ℕ → ℝ) (good : Set S) (n : ℕ) (l : Ordered.Offers) : Set S :=
  let F := stickyFamily X hor good
  let s := F.sample n l
  let R := Real.log (2 + n) ^ 3
  {ω | ¬ ∀ᵐ o ∂F.ν n, 0 < s.weight o ω →
    X.α * s.price o ω ≤ 16 * (2 + R) ^ 2 ∧
    (∀ D : ℝ, 4 ≤ D → ((⌊X.α * o.1⌋, o.2), ω) ∈ s.counted D) ∧
    (∀ L : ℝ, 5 * R + 5 ≤ L → s.capped (L / X.d) o ω = s.price o ω) ∧
    PathsAt (X.N ω) (X.B ω) (hor n) l o ((5 * R + 5) / X.d)}

/-- The cuts of one cell of sticky length one have measure at most one. -/
lemma cell_measure {α : ℝ} (hα : 0 < α) (N : ℝ) (q : ℤ × ℤ) :
    cuts α N {o | (⌊α * o.1⌋,o.2) = q} ≤ 1 := by
  have h : {o : Cut | (⌊α * o.1⌋,o.2) = q} =
      Ico ((q.1 : ℝ) / α) ((q.1 + 1) / α) ×ˢ {q.2} := by
    ext o
    simp only [mem_ofPred_eq,Prod.ext_iff,mem_prod,mem_Ico,mem_singleton_iff,Int.floor_eq_iff,
      div_le_iff₀ hα,lt_div_iff₀ hα,mul_comm α]
  rw [h,cuts,Measure.prod_prod,Measure.count_singleton,mul_one,smul_apply,smul_eq_mul]
  calc _ ≤ ENNReal.ofReal α * volume (Ico ((q.1 : ℝ) / α) ((q.1 + 1) / α)) := by
        gcongr; exact Measure.restrict_le_self
    _ = 1 := by
        rw [Real.volume_Ico,← ENNReal.ofReal_mul hα.le,← ENNReal.ofReal_one]
        congr 1
        field_simp
        ring

/-- A weight at most c whose cuts lie in counted cells. -/
lemma cells_counted {α N : ℝ} (hα : 0 < α) {f : Cut → ℝ≥0∞} {T : Set (ℤ × ℤ)} {c : ℝ≥0∞}
    (h : ∀ᵐ o ∂cuts α N, f o ≠ 0 → f o ≤ c ∧ (⌊α * o.1⌋,o.2) ∈ T) :
    ∫⁻ o, f o ∂cuts α N ≤ c * Measure.count T := by
  have hm : Measurable fun o : Cut => (⌊α * o.1⌋,o.2) :=
    (Int.measurable_floor.comp (measurable_fst.const_mul α)).prodMk measurable_snd
  set A : Set Cut := {o | (⌊α * o.1⌋,o.2) ∈ T}
  have hA : MeasurableSet A := hm T.to_countable.measurableSet
  have hν : cuts α N A ≤ Measure.count T := by
    have e : A = ⋃ q : T, {o : Cut | (⌊α * o.1⌋,o.2) = q.1} := by ext o; simp [A]
    rw [e,Measure.count_apply T.to_countable.measurableSet]
    calc _ ≤ ∑' q : T, cuts α N {o : Cut | (⌊α * o.1⌋,o.2) = q.1} := measure_iUnion_le _
      _ ≤ ∑' _ : T, 1 := tsum_le_tsum fun q => cell_measure hα N q.1
      _ = _ := by simp
  calc _ ≤ ∫⁻ o, A.indicator (fun _ => c) o ∂cuts α N := by
        refine lintegral_mono_ae ?_
        filter_upwards [h] with o ho
        by_cases h0 : f o = 0
        · simp [h0]
        · rw [indicator_of_mem (show o ∈ A from (ho h0).2)]
          exact (ho h0).1
    _ = c * cuts α N A := lintegral_indicator_const hA c
    _ ≤ _ := by gcongr

/-- Off the exceptional event the total weight is at most a power of the logarithm for each counted
pair. -/
lemma mass_count (hG : GoodSetP X.law X.N X.B hor good) {n : ℕ} (h0 : 0 ≤ hor n)
    {l : Ordered.Offers} {ω : S} (hω : ω ∉ wrong X hor good n l) :
    stickyMass X (stickyFamily X hor good) n ((stickyFamily X hor good).sample n l) univ ω ≤
      ENNReal.ofReal (16 * (2 + Real.log (2 + n) ^ 3) ^ 2 + 2) *
        ((stickyFamily X hor good).sample n l).count 4 ω := by
  have hs := regular X hG h0 l
  have hω := not_not.1 hω
  unfold stickyMass
  rw [Measure.restrict_univ]
  refine cells_counted X.pos ?_
  filter_upwards [hω] with o ho hne
  obtain ⟨a,b,-⟩ := ho (sticky_pos X hs (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hne)))
  exact ⟨ENNReal.ofReal_le_ofReal (add_le_add a (D1.meeting_boundsP n l o ω).2),
    b 4 le_rfl⟩

/-- No weight on a set of cuts. -/
lemma mass_zero {F : PFamily S} {n : ℕ} {s : Sample S} {E : Set Cut} {ω : S}
    (hE : MeasurableSet E) (h : ∀ᵐ o ∂F.ν n, o ∈ E → stickyWeight X s o ω ≤ 0) :
    stickyMass X F n s E ω = 0 := by
  unfold stickyMass
  rw [setLIntegral_congr_fun_ae hE (g := fun _ => 0)
    (h.mono fun o ho ha => ENNReal.ofReal_eq_zero.2 (ho ha))]
  simp

/-- The weight is not positive where that of the sample is not. -/
lemma sticky_nonpos {s : Sample S} (hs : s.Regular) {o : Cut} {ω : S} (h : ¬ 0 < s.weight o ω) :
    stickyWeight X s o ω ≤ 0 := not_lt.1 fun h' => h (sticky_pos X hs h')

/-- What truncation loses is part of the total weight. -/
lemma lost_le {F : PFamily S} {n : ℕ} {s : Sample S} (hs : s.Regular) {L : ℝ} (hL : 0 < L) (ω : S) :
    lostMass X F n s L ω ≤ stickyMass X F n s univ ω := by
  unfold lostMass stickyMass
  rw [Measure.restrict_univ]
  refine lintegral_mono fun o => ENNReal.ofReal_le_ofReal ?_
  have a := hs.capped_nonneg (L / X.d) o ω (div_pos hL (CutWitness.root_pos X))
  have b := hs.meeting_nonneg o ω
  have c := mul_nonneg X.pos.le a
  unfold stickyWeight
  linarith

/-- Off the exceptional event truncation loses nothing. -/
lemma lost_zero (hG : GoodSetP X.law X.N X.B hor good) {n : ℕ} (h0 : 0 ≤ hor n)
    {l : Ordered.Offers} {ω : S} (hω : ω ∉ wrong X hor good n l) {L : ℝ} (hL0 : 0 < L)
    (hL : 5 * Real.log (2 + n) ^ 3 + 5 ≤ L) :
    lostMass X (stickyFamily X hor good) n ((stickyFamily X hor good).sample n l) L ω = 0 := by
  have hs := regular X hG h0 l
  have hω := not_not.1 hω
  unfold lostMass
  rw [lintegral_congr_ae (g := fun _ => 0)]
  · simp
  filter_upwards [hω] with o ho
  refine ENNReal.ofReal_eq_zero.2 ?_
  by_cases hw : 0 < ((stickyFamily X hor good).sample n l).weight o ω
  · rw [(ho hw).2.2.1 L hL,sub_self,mul_zero]
  · have a := hs.capped_nonneg (L / X.d) o ω (div_pos hL0 (CutWitness.root_pos X))
    have b := hs.meeting_nonneg o ω
    refine mul_nonpos_of_nonneg_of_nonpos X.pos.le ?_
    simp only [Sample.weight,not_lt] at hw
    linarith

end OneDiagram

/-! ### Thresholds -/

/-- The witnesses, from one size on. -/
lemma witness_ev.{v} (hW : CutWitness.{v}) (hC : 1 ≤ C₀) {J : ℝ} (hJ : 0 < J) :
    ∀ᶠ n : ℕ in atTop, ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (hor : ℕ → ℝ)
      (good : Set S), GoodSetP X.law X.N X.B hor good → (n : ℝ) ≤ X.α * hor n →
        X.α * hor n ≤ (n : ℝ) ^ C₀ → ∀ l : Ordered.Offers, StartsIn (X.α * hor n) l →
          X.law (wrong X hor good n l) ≤ ENNReal.ofReal ((n : ℝ) ^ (-J)) := by
  obtain ⟨n₀,-,h⟩ := hW C₀ J hC hJ
  filter_upwards [eventually_ge_atTop n₀] with n hn S _ X hor good hG h1 h2 l hl
  rw [← ENNReal.ofReal_toReal (measure_ne_top X.law _)]
  exact ENNReal.ofReal_le_ofReal (h S X hor good hG n hn h1 h2 l hl)

lemma log_ge (c : ℝ) : ∀ᶠ n : ℕ in atTop, c ≤ Real.log (2 + n) :=
  log_large.eventually_ge_atTop c

/-- The factor for each counted pair is at most a small power. -/
lemma cap_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    16 * (2 + Real.log (2 + n) ^ 3) ^ 2 + 2 ≤ (n : ℝ) ^ ε := by
  obtain ⟨C,hC,h⟩ := log_power ((6 : ℕ) : ℝ) (half_pos hε)
  filter_upwards [h,log_ge 1,const_power (146 * C) (half_pos hε),eventually_ge_atTop 1]
    with n h h1 h2 h3
  have n0 : (0 : ℝ) < n := by exact_mod_cast h3
  rw [Real.rpow_natCast] at h
  set u := Real.log (2 + n) ^ 3 with hu
  have u1 : 1 ≤ u := one_le_pow₀ h1
  have u2 : Real.log (2 + n) ^ 6 = u ^ 2 := by rw [hu]; ring
  rw [u2] at h
  calc _ ≤ 146 * u ^ 2 := by nlinarith
    _ ≤ 146 * (C * (n : ℝ) ^ (ε / 2)) := by gcongr
    _ = 146 * C * (n : ℝ) ^ (ε / 2) := by ring
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by gcongr
    _ = _ := by rw [← Real.rpow_add n0]; congr 1; ring

/-- The cap of the book is above the slack of the witnesses. -/
lemma cap_room : ∀ᶠ n : ℕ in atTop,
    5 * Real.log (2 + n) ^ 3 + 5 ≤ Real.log (2 + n) ^ 4 := by
  filter_upwards [log_ge 10] with n h
  have h3 : 1 ≤ Real.log (2 + n) ^ 3 := one_le_pow₀ (by linarith)
  calc _ ≤ 10 * Real.log (2 + n) ^ 3 := by linarith
    _ ≤ Real.log (2 + n) * Real.log (2 + n) ^ 3 := by gcongr
    _ = _ := by ring

/-- One copy of a probability is at most two. -/
lemma le_two {x : ℝ} (hx : 0 ≤ x) : ENNReal.ofReal x ≤ ENNReal.ofReal (2 * x) :=
  ENNReal.ofReal_le_ofReal (by linarith)

/-! ### The lemma -/

variable {a b R t₀ : ℝ}

/-- E:mix-66, first line. -/
lemma total_weight.{v} (hs : UniformScale.{v}) (hW : CutWitness.{v}) (hZ : UniformCutCount.{v})
    (hr : PowerRatioWith.{v} a b R t₀) (hC : 2 ≤ C₀) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ c₀ : ℝ, 0 < c₀ → ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ForLists.{v} C₀ c₀ (gapPower a b / 4) n₀ fun _ _ X F n s =>
        lpSize X.law p (stickyMass X F n s univ) ≤ ENNReal.ofReal (M * (n : ℝ) ^ ε) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K,hK,hZ⟩ := (hZ a b R t₀ hr C₀ hC).1 p (ε/2) hp (half_pos hε)
  refine ⟨K + 1,by linarith,fun c₀ hc => lists_of_ev ?_⟩
  have hJ := rarePower_pos (C₀ := C₀) (by linarith) hp zero_le_one
  filter_upwards [ev_of_lists (hZ c₀ 4 hc (by norm_num)),witness_ev (C₀ := C₀) hW (by linarith) hJ,
    starts_room hs hr (C₀ := C₀) (by linarith),rare_weight.{v} (C₀ := C₀) (J := 1) hp,
    cap_small (half_pos hε),eventually_ge_atTop 1] with n hZ hW hroom hrare hcap hn
  intro S _ X hor good hG h1 h2 A hA g hg l hl
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by linarith
  have hst : StartsIn (X.α * hor n) l :=
    lists_start hl ((hroom S X A hA g hg).trans h1) (by linarith)
  have hh : 0 ≤ hor n := (pos_of_mul_pos_right (by linarith) X.pos.le).le
  have hE := (hW S X hor good hG h1 h2 l hst).trans (le_two (by positivity))
  have hZ := moment_le hp (by positivity) (hZ S X hor good hG h1 h2 A hA g hg l hl)
  set F := stickyFamily X hor good
  set s := F.sample n l
  set E := wrong X hor good n l
  set M := 16 * (2 + Real.log (2 + n) ^ 3) ^ 2 + 2
  have hM : 0 ≤ M := by positivity
  have hbad := hrare S X hor good hG l (n1.trans h1) h2 hst (toMeasurable X.law E)
    (by rw [measure_toMeasurable]; exact hE)
  have hcount : ∫⁻ ω in (toMeasurable X.law E)ᶜ, stickyMass X F n s univ ω ^ p ∂X.law ≤
      ENNReal.ofReal (((n : ℝ) ^ (ε/2)) ^ p) * ENNReal.ofReal ((K * (n : ℝ) ^ (ε/2)) ^ p) := by
    calc _ ≤ ∫⁻ ω in (toMeasurable X.law E)ᶜ,
          ENNReal.ofReal (((n : ℝ) ^ (ε/2)) ^ p) * s.count 4 ω ^ p ∂X.law := by
          refine setLIntegral_mono' (measurableSet_toMeasurable _ _).compl fun ω hω => ?_
          have := mass_count X hG hh fun he => hω (subset_toMeasurable X.law E he)
          calc _ ≤ (ENNReal.ofReal ((n : ℝ) ^ (ε/2)) * s.count 4 ω) ^ p := by
                refine ENNReal.rpow_le_rpow (this.trans ?_) hp0.le
                gcongr
            _ = _ := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
                ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (((n : ℝ) ^ (ε/2)) ^ p) * s.count 4 ω ^ p ∂X.law :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (((n : ℝ) ^ (ε/2)) ^ p) * ∫⁻ ω, s.count 4 ω ^ p ∂X.law :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr
  refine lpSize_le hp (by positivity) ?_
  rw [← lintegral_add_compl _ (measurableSet_toMeasurable X.law E)]
  refine (add_le_add hbad hcount).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (n : ℝ) ^ (ε/2) * (K * (n : ℝ) ^ (ε/2)) = K * (n : ℝ) ^ ε := by
    rw [mul_left_comm,← Real.rpow_add n0]
    congr 2
    ring
  have h3 : (n : ℝ) ^ (-(1:ℝ)) ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
  rw [← Real.mul_rpow (by positivity) (by positivity),e]
  calc _ ≤ ((n : ℝ) ^ ε) ^ p + (K * (n : ℝ) ^ ε) ^ p := by gcongr
    _ ≤ ((n : ℝ) ^ ε + K * (n : ℝ) ^ ε) ^ p :=
        Real.add_rpow_le_rpow_add (by positivity) (by positivity) hp
    _ = _ := by congr 1; ring

/-- E:mix-66, second line. -/
lemma early_weight.{v} (hs : UniformScale.{v}) (hW : CutWitness.{v}) (hZ : UniformCutCount.{v})
    (hr : PowerRatioWith.{v} a b R t₀) (hC : 2 ≤ C₀) {p ε J : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    (hJ : 0 < J) (hc : 0 < c₀) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ForLists.{v} C₀ c₀ (min (gapPower a b / 4) (gapPower a b * ε / 2)) n₀ fun _ _ X F n s =>
        lpSize X.law p (stickyMass X F n s {o | X.α * o.1 ≤ (n : ℝ) ^ (1 - ε)}) ≤
          ENNReal.ofReal ((n : ℝ) ^ (-J)) := by
  have hp0 : 0 < p := by linarith
  have hJ' := rarePower_pos (C₀ := C₀) (by linarith) hp hJ.le
  have hZ := ev_of_lists ((hZ a b R t₀ hr C₀ hC).2 ε _ c₀ 4 hε hJ' hc (by norm_num))
  refine lists_of_ev ?_
  filter_upwards [hZ,witness_ev (C₀ := C₀) hW (by linarith) hJ',
    starts_room hs hr (C₀ := C₀) (by linarith),rare_weight.{v} (C₀ := C₀) (J := J) hp,
    eventually_ge_atTop 1] with n hZ hW hroom hrare hn
  intro S _ X hor good hG h1 h2 A hA g hg l hl
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hst : StartsIn (X.α * hor n) l :=
    lists_start hl ((hroom S X A hA g ⟨hg.1,hg.2.trans (min_le_left _ _)⟩).trans h1) (by linarith)
  have hh : 0 ≤ hor n := (pos_of_mul_pos_right (by linarith) X.pos.le).le
  have hreg := regular X hG hh l
  have hE := hW S X hor good hG h1 h2 l hst
  have hZ := hZ S X hor good hG h1 h2 A hA g hg l hl
  set F := stickyFamily X hor good
  set s := F.sample n l
  set E := wrong X hor good n l
  set E' := {ω | ∃ q : ℤ × ℤ, (q, ω) ∈ s.counted 4 ∧ (q.1 : ℝ) ≤ (n : ℝ) ^ (1 - ε)}
  have hE' : X.law E' ≤ ENNReal.ofReal ((n : ℝ) ^ (-rarePower C₀ p J)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top X.law _)]
    exact ENNReal.ofReal_le_ofReal hZ
  refine lpSize_le hp (by positivity) ((zero_off X.law (U := stickyMass X F n s univ)
    (E := E ∪ E') hp0 (mass_mono X F n s _) fun ω hω => ?_).trans
      (hrare S X hor good hG l (n1.trans h1) h2 hst _ ?_))
  · rw [mem_union,not_or] at hω
    refine mass_zero X (measurableSet_le (measurable_fst.const_mul _) measurable_const) ?_
    filter_upwards [not_not.1 hω.1] with o ho ht
    refine sticky_nonpos X hreg fun hw => hω.2 ⟨_,(ho hw).2.1 4 le_rfl,(Int.floor_le _).trans ht⟩
  · rw [measure_toMeasurable]
    refine (measure_union_le _ _).trans ((add_le_add hE hE').trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),two_mul]

/-- E:mix-66, third line. -/
lemma lost_weight.{v} (hs : UniformScale.{v}) (hW : CutWitness.{v})
    (hr : PowerRatioWith.{v} a b R t₀) (hC : 2 ≤ C₀) {p J : ℝ} (hp : 1 ≤ p) (hJ : 0 < J) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ForLists.{v} C₀ c₀ (gapPower a b / 4) n₀ fun _ _ X F n s =>
      ∀ L : ℝ, Real.log (2 + n) ^ 4 ≤ L →
        lpSize X.law p (lostMass X F n s L) ≤ ENNReal.ofReal ((n : ℝ) ^ (-J)) := by
  have hp0 : 0 < p := by linarith
  have hJ' := rarePower_pos (C₀ := C₀) (by linarith) hp hJ.le
  refine lists_of_ev ?_
  filter_upwards [witness_ev (C₀ := C₀) hW (by linarith) hJ',cap_room,
    starts_room hs hr (C₀ := C₀) (by linarith),rare_weight.{v} (C₀ := C₀) (J := J) hp,
    eventually_ge_atTop 1] with n hW hcap hroom hrare hn
  intro S _ X hor good hG h1 h2 A hA g hg l hl L hL
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by linarith)
  have hL5 := hcap.trans hL
  have hL0 : 0 < L := by
    have : 0 ≤ Real.log (2 + n) ^ 3 := by positivity
    linarith
  have hst : StartsIn (X.α * hor n) l :=
    lists_start hl ((hroom S X A hA g hg).trans h1) (by linarith)
  have hh : 0 ≤ hor n := (pos_of_mul_pos_right (by linarith) X.pos.le).le
  refine lpSize_le hp (by positivity) ((zero_off X.law (E := wrong X hor good n l) hp0
    (lost_le X (regular X hG hh l) hL0) fun ω hω => lost_zero X hG hh hω hL0 hL5).trans
      (hrare S X hor good hG l (n1.trans h1) h2 hst _ ?_))
  rw [measure_toMeasurable]
  exact (hW S X hor good hG h1 h2 l hst).trans (le_two (by positivity))

/-- **L:mix-cut-mass** from D2 and L:mix-cuts. -/
theorem cutWeightSupply.{v} : CutWeightSupply.{v} := fun hs hW hZ _ _ _ _ hr _ hC =>
  ⟨fun _ _ hp hε => total_weight hs hW hZ hr hC hp hε,
    fun _ _ _ _ hp hε hJ hc => early_weight hs hW hZ hr hC hp hε hJ hc,
    fun _ _ _ hp hJ _ => lost_weight hs hW hr hC hp hJ⟩

end TetrominoDeposition.Mix.NearCuts
