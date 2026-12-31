/-
Le Chen. The change of the translated maximum when the cut runs over the horizon is the finite
sum of its jumps at the launches, indexed as in the insertion formula.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.InsertJump
public import TetrominoDeposition.Exchange.PriceIdentity.Coalescence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable Speed.AffineTails

namespace Telescope

/-- A step function with left values `L` at the points of `T` changes by its jumps. -/
lemma step_sum {f L : ℝ → ℝ} {H : ℝ} (T : Finset ℝ) (hT : ∀ u ∈ T, 0 < u)
    (hc : ∀ s t, 0 ≤ s → s ≤ t → t ≤ H → (∀ u ∈ T, ¬ (s < u ∧ u ≤ t)) → f t = f s)
    (hL : ∀ u ∈ T, u ≤ H → ∃ s₀ < u, ∀ s, 0 ≤ s → s₀ < s → s < u → f s = L u) :
    ∀ (k : ℕ) (t : ℝ), (T.filter (· ≤ t)).card = k → 0 ≤ t → t ≤ H →
      f t - f 0 = ∑ u ∈ T.filter (· ≤ t), (f u - L u) := by
  intro k
  induction k with
  | zero =>
    intro t hk h0 hH
    have he : T.filter (· ≤ t) = ∅ := Finset.card_eq_zero.1 hk
    have hn : ∀ u ∈ T, ¬ (0 < u ∧ u ≤ t) := fun u hu h => by
      have hm : u ∈ T.filter (· ≤ t) := Finset.mem_filter.2 ⟨hu, h.2⟩
      rw [he] at hm
      exact absurd hm (Finset.notMem_empty u)
    rw [he, Finset.sum_empty, hc 0 t le_rfl h0 hH hn, sub_self]
  | succ k ih =>
    intro t hk h0 hH
    have hne : (T.filter (· ≤ t)).Nonempty := Finset.card_pos.1 (by omega)
    set u := (T.filter (· ≤ t)).max' hne with hu
    have hum : u ∈ T.filter (· ≤ t) := Finset.max'_mem _ _
    obtain ⟨huT, hut⟩ := Finset.mem_filter.1 hum
    have hmax : ∀ v ∈ T, v ≤ t → v ≤ u := fun v hv hvt =>
      Finset.le_max' _ v (Finset.mem_filter.2 ⟨hv, hvt⟩)
    have hu0 := hT u huT
    have h1 : f t = f u := hc u t hu0.le hut hH fun v hv h => absurd (hmax v hv h.2) (not_le.2 h.1)
    obtain ⟨s₀, hs₀, hs⟩ := hL u huT (hut.trans hH)
    set W : Finset ℝ := insert s₀ (insert 0 (T.filter (· < u))) with hW
    have hWne : W.Nonempty := ⟨s₀, Finset.mem_insert_self _ _⟩
    have hWlt : W.max' hWne < u := by
      rw [Finset.max'_lt_iff]
      intro v hv
      rw [hW, Finset.mem_insert, Finset.mem_insert, Finset.mem_filter] at hv
      rcases hv with rfl | rfl | hv
      · exact hs₀
      · exact hu0
      · exact hv.2
    obtain ⟨s, hs1, hs2⟩ := exists_between hWlt
    have hge : ∀ v ∈ W, v < s := fun v hv => (Finset.le_max' W v hv).trans_lt hs1
    have hs0 : 0 ≤ s := (hge 0 (by simp [hW])).le
    have hss : s₀ < s := hge s₀ (by simp [hW])
    have hfil : T.filter (· ≤ s) = (T.filter (· ≤ t)).erase u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hv, hvs⟩
        exact ⟨(hvs.trans_lt hs2).ne, hv, (hvs.trans hs2.le).trans hut⟩
      · rintro ⟨hvu, hv, hvt⟩
        have hlt : v < u := lt_of_le_of_ne (hmax v hv hvt) hvu
        exact ⟨hv, (hge v (by simp [hW, hv, hlt])).le⟩
    have hcard : (T.filter (· ≤ s)).card = k := by
      rw [hfil, Finset.card_erase_of_mem hum, hk]
      rfl
    have h2 := ih s hcard hs0 ((hs2.le.trans hut).trans hH)
    rw [hfil, hs s hs0 hss hs2] at h2
    rw [← Finset.add_sum_erase _ _ hum, ← h2, h1]
    ring

section Clocks
variable {n : Counts} {b : Bits} {hor : Time} {l : Ordered.Offers} {bp : ℝ}

lemma point_ring (hn : regular n) {a : ℤ} {m : Bool} {k : ℕ}
    (hk : k < fieldOf n b (a, m) hor) :
    (ring n a (point (fieldOf n b) (a, m) hor k) ∧
      b (a, leftLim (n a) (point (fieldOf n b) (a, m) hor k)) = m) ∧
      leftLim (stream m n b a) (point (fieldOf n b) (a, m) hor k) = k := by
  have hs : regular (stream m n b) := ((decomposition n hn b).2 m).1
  have h := arrival_spec (n := stream m n b) hs (a := a) (t := hor) hk
  exact ⟨(stream_ring hn b m).1 h.1, h.2⟩

lemma point_le (a : ℤ) (m : Bool) (k : ℕ) : point (fieldOf n b) (a, m) hor k ≤ hor :=
  arrival_horizon (stream m n b) a hor k

/-- Every ring by the horizon is a point of its tag. -/
lemma ring_point (hn : regular n) {a : ℤ} {u : Time} (hr : ring n a u) (hu : u ≤ hor) :
    ∃ m k, k < fieldOf n b (a, m) hor ∧ point (fieldOf n b) (a, m) hor k = u := by
  set m := b (a, leftLim (n a) u) with hm
  have hs : regular (stream m n b) := ((decomposition n hn b).2 m).1
  have h := arrival_of_ring hs ((stream_ring hn b m).2 ⟨hr, hm.symm⟩) hu
  exact ⟨m, _, h.1, h.2⟩

/-- The jump at a ring away from the cone box is zero. -/
lemma ringJump_off (hn : good n) {u : Time} (hu : u ≤ hor) {a : ℤ} (hr : ring n a u)
    (hbp : bp ∉ tiePrices l) (ha : a ∉ bxG n hor l) : ringJump n b u hor l bp a = 0 := by
  have h1 : a ∉ gConeBox n hor l := fun h => ha (Finset.mem_union_left _ h)
  have h2 : a + 1 ∉ gConeBox n hor l := fun h => ha (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨a + 1, h, by ring⟩))
  have f1 := fArr_eq_bot_of_not_mem_gConeBox' (b := b) hn hu l bp h1
  have f2 := fArr_eq_bot_of_not_mem_gConeBox' (b := b) hn hu l bp h2
  unfold ringJump
  rw [gBot_eq_kBotJ_of_ring hn hr.1 hr rfl l bp,
    gLeftBot_eq_gvBot hn hr.1 hu rfl l bp (fun h => hbp (tieSetU_subset _ _ h)),
    kBotJ_eq_gSup_of_P_bot (shiftArr_fArr_eq_bot_of_not_mem f1 f2),
    gvBot_eq_gSup_of_f_bot f1, sub_self]

/-- The sites whose launches can move the maximum. -/
def sites (n : Counts) (hor : Time) (l : Ordered.Offers) : Finset ℤ :=
  (coneAnchors n hor (winBoxAll n hor l) ∪ coneAnchors n hor (gConeBox n hor l)) ∪ bxG n hor l

/-- The launches of these sites by the horizon. -/
def launches (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) :
    Finset (Σ _ : ℤ × Bool, ℕ) :=
  (sites n hor l ×ˢ Finset.univ).sigma fun p => Finset.range (fieldOf n b p hor)

/-- The time of a launch. -/
def time (n : Counts) (b : Bits) (hor : Time) (q : Σ _ : ℤ × Bool, ℕ) : ℝ :=
  (point (fieldOf n b) q.1 hor q.2 : ℝ)

/-- The value just before a ring, whatever its site is. -/
def leftVal (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) (bp u : ℝ) : ℝ :=
  if h : ∃ a, ring n a u.toNNReal then
    WithBot.unbotD 0 (BelowMeas.gLeftBot n b u.toNNReal h.choose hor l bp) else 0

lemma leftVal_ring (hn : regular n) {a : ℤ} {u : Time} (hr : ring n a u) :
    leftVal n b hor l bp (u : ℝ) =
      WithBot.unbotD 0 (BelowMeas.gLeftBot n b u a hor l bp) := by
  have h : ∃ a, ring n a (u : ℝ).toNNReal := ⟨a, by rwa [Real.toNNReal_coe]⟩
  unfold leftVal
  rw [dite_eq_left h]
  have hc : h.choose = a := ring_unique_site hn (u := u)
    (by simpa only [Real.toNNReal_coe] using h.choose_spec) hr
  rw [hc, Real.toNNReal_coe]

lemma mem_launches {q : Σ _ : ℤ × Bool, ℕ} : q ∈ launches n b hor l ↔
    q.1.1 ∈ sites n hor l ∧ q.2 < fieldOf n b q.1 hor := by
  simp only [launches, Finset.mem_sigma, Finset.mem_product, Finset.mem_univ, and_true,
    Finset.mem_range]

lemma time_inj (hn : regular n) :
    Set.InjOn (time n b hor) (launches n b hor l : Set (Σ _ : ℤ × Bool, ℕ)) := by
  rintro ⟨⟨a, m⟩, k⟩ hq ⟨⟨a', m'⟩, k'⟩ hq' h
  have hk := (mem_launches.1 (Finset.mem_coe.1 hq)).2
  have hk' := (mem_launches.1 (Finset.mem_coe.1 hq')).2
  have h1 := point_ring (b := b) hn hk
  have h2 := point_ring (b := b) hn hk'
  have hu : point (fieldOf n b) (a, m) hor k = point (fieldOf n b) (a', m') hor k' :=
    NNReal.coe_injective h
  dsimp only at h1 h2
  rw [← hu] at h2
  obtain rfl := ring_unique_site hn h1.1.1 h2.1.1
  obtain rfl : m = m' := h1.1.2.symm.trans h2.1.2
  obtain rfl : k = k' := h1.2.symm.trans h2.2
  rfl

/-- A ring time of either cone box is a launch time. -/
lemma ringTime_mem (hn : regular n) {J : Finset ℤ}
    (hJ : coneAnchors n hor J ⊆ sites n hor l) {u : ℝ} (hu : u ∈ ringTimesSet n hor J) :
    u ∈ (launches n b hor l).image (time n b hor) := by
  obtain ⟨u', ⟨hle, a, ha, hr⟩, rfl⟩ := hu
  obtain ⟨m, k, hk, hp⟩ := ring_point (b := b) hn hr hle
  exact Finset.mem_image.2 ⟨⟨(a, m), k⟩, mem_launches.2 ⟨hJ ha, hk⟩, by
    unfold time
    rw [hp]⟩

end Clocks

end Telescope

open Telescope

variable {n : Counts} {b : Bits} {hor : Time} {l : Ordered.Offers} {bp : ℝ}

/-- The change of the translated maximum over the horizon is the sum of its jumps at the
launches, a finite sum. -/
theorem gBase_telescope (hn : good n) (he : exactDepth n) (hbp : bp ∉ tiePrices l) :
    ∃ A : Finset ℤ,
      (∀ a ∉ A, ∀ (m : Bool) (k : ℕ), k < fieldOf n b (a, m) hor →
        ringJump n b (point (fieldOf n b) (a, m) hor k) hor l bp a = 0) ∧
      gBase n b hor hor l bp - gBase n b 0 hor l bp =
        ∑ a ∈ A, ∑ m : Bool, ∑ k ∈ Finset.range (fieldOf n b (a, m) hor),
          ringJump n b (point (fieldOf n b) (a, m) hor k) hor l bp a := by
  refine ⟨sites n hor l, fun a ha m k hk => ?_, ?_⟩
  · exact ringJump_off hn (point_le a m k) (point_ring hn.1 hk).1.1 hbp
      fun h => ha (Finset.mem_union_right _ h)
  set T := (launches n b hor l).image (time n b hor) with hT
  have hmem : ∀ u ∈ T, ∃ (a : ℤ) (v : Time), u = v ∧ ring n a v ∧ v ≤ hor := by
    intro u hu
    obtain ⟨⟨⟨a, m⟩, k⟩, hq, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨a, _, rfl, (point_ring hn.1 (mem_launches.1 hq).2).1.1, point_le a m k⟩
  have key := step_sum (f := fun s => gBase n b s.toNNReal hor l bp)
    (L := leftVal n b hor l bp) (H := hor) T
    (fun u hu => by
      obtain ⟨a, v, rfl, hr, _⟩ := hmem u hu
      exact_mod_cast hr.1)
    (fun s t h0 hst ht hno => by
      have ht0 := h0.trans hst
      have hs' : ((s.toNNReal : Time) : ℝ) = s := Real.coe_toNNReal s h0
      have ht' : ((t.toNNReal : Time) : ℝ) = t := Real.coe_toNNReal t ht0
      have h1 : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
      have h2 : t.toNNReal ≤ hor := Real.toNNReal_le_iff_le_coe.2 ht
      have hJ1 : coneAnchors n hor (winBoxAll n hor l) ⊆ sites n hor l :=
        Finset.subset_union_left.trans Finset.subset_union_left
      have hJ2 : coneAnchors n hor (gConeBox n hor l) ⊆ sites n hor l :=
        Finset.subset_union_right.trans Finset.subset_union_left
      have h3 := gBot_eq_between (b := b) (bp := bp) (l := l) hn (h1.trans h2) h1 le_rfl h2
        (fun u hu h => hno u (ringTime_mem hn.1 hJ1 hu) (by rwa [hs', ht'] at h))
        (fun u hu h => hno u (ringTime_mem hn.1 hJ2 hu) (by rwa [hs', ht'] at h))
      change WithBot.unbotD 0 _ = WithBot.unbotD 0 _
      rw [h3])
    (fun u hu _ => by
      obtain ⟨a, v, rfl, hr, hv⟩ := hmem u hu
      have htie := fun L => fun h => hbp (tieSetU_subset (n := n) (b := b) (r := v) (hor := hor)
        (l := l) a L h)
      obtain ⟨s₀, hs₀, hs⟩ := exists_below_gBot_eq_gvBot (b := b) hn he hr.1 hv hr rfl l bp
        (htie _)
      refine ⟨s₀, by exact_mod_cast hs₀, fun s h0 h1 h2 => ?_⟩
      have h3 := hs s.toNNReal ⟨by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s h0]; exact h1, by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s h0]; exact h2⟩
      change WithBot.unbotD 0 _ = _
      rw [leftVal_ring hn.1 hr, h3, gLeftBot_eq_gvBot hn hr.1 hv rfl l bp (htie _)])
    _ hor rfl hor.coe_nonneg le_rfl
  have hfil : T.filter (· ≤ (hor : ℝ)) = T := Finset.filter_true_of_mem fun u hu => by
    obtain ⟨a, v, rfl, _, hv⟩ := hmem u hu
    exact_mod_cast hv
  rw [hfil, hT, Finset.sum_image (time_inj hn.1)] at key
  simp only [Real.toNNReal_coe, Real.toNNReal_zero] at key
  rw [key, launches, Finset.sum_sigma, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun k hk => ?_
  have hr := (point_ring (b := b) hn.1 (Finset.mem_range.1 hk)).1.1
  unfold time ringJump
  rw [leftVal_ring hn.1 hr, Real.toNNReal_coe]
  rfl

/-- The total of the positive jumps and of the negative jumps at the launches. -/
def jumpTotal (σ : ℝ) (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) (bp : ℝ) :
    ℝ≥0∞ :=
  ∑' a : ℤ, ∑ m : Bool, ∑ k ∈ Finset.range (fieldOf n b (a, m) hor),
    ENNReal.ofReal (σ * ringJump n b (point (fieldOf n b) (a, m) hor k) hor l bp a)

/-- The change of the translated maximum is the positive total minus the negative total. -/
theorem gBase_change_totals (hn : good n) (he : exactDepth n) (hbp : bp ∉ tiePrices l) :
    jumpTotal 1 n b hor l bp ≠ ⊤ ∧ jumpTotal (-1) n b hor l bp ≠ ⊤ ∧
      gBase n b hor hor l bp - gBase n b 0 hor l bp =
        (jumpTotal 1 n b hor l bp).toReal - (jumpTotal (-1) n b hor l bp).toReal := by
  obtain ⟨A, h0, hs⟩ := gBase_telescope (b := b) (hor := hor) hn he hbp
  have hfin : ∀ σ : ℝ, jumpTotal σ n b hor l bp =
      ∑ a ∈ A, ∑ m : Bool, ∑ k ∈ Finset.range (fieldOf n b (a, m) hor),
        ENNReal.ofReal (σ * ringJump n b (point (fieldOf n b) (a, m) hor k) hor l bp a) := by
    intro σ
    refine tsum_eq_sum fun a ha => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k hk => ?_
    rw [h0 a ha m k (Finset.mem_range.1 hk), mul_zero, ENNReal.ofReal_zero]
  have hne : ∀ σ : ℝ, jumpTotal σ n b hor l bp ≠ ⊤ := fun σ => by
    rw [hfin σ]
    exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.sum_ne_top.2 fun _ _ =>
      ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
  have hval : ∀ σ : ℝ, (jumpTotal σ n b hor l bp).toReal =
      ∑ a ∈ A, ∑ m : Bool, ∑ k ∈ Finset.range (fieldOf n b (a, m) hor),
        max (σ * ringJump n b (point (fieldOf n b) (a, m) hor k) hor l bp a) 0 := by
    intro σ
    rw [hfin σ, ENNReal.toReal_sum fun _ _ => ENNReal.sum_ne_top.2 fun _ _ =>
      ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.toReal_sum fun _ _ => ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun k _ => ENNReal.toReal_ofReal'
  refine ⟨hne 1, hne (-1), ?_⟩
  rw [hs, hval, hval]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [one_mul, neg_one_mul]
  exact (max_zero_sub_eq_self _).symm

end TetrominoDeposition.Exchange.PriceIdentity
