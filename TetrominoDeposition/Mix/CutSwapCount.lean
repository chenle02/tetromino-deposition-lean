/-
Le Chen. Proof of `CutSwapCount`: the change of law for one cut with the count
of the choices. The slab is below the cut, so the new clocks have the old cut. Hence the wins with
different positions of the cut are disjoint, and only the choices are counted.
-/
module

public import TetrominoDeposition.Mix.CutSwapLaw
public import TetrominoDeposition.Mix.SurgeryTimes
public import TetrominoDeposition.Mix.TouchPaths

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf clocks_meas fieldOf marks)
open Cell.ContactMarks (times times_iff lastTimes lastTimes_meas cutGate cutGate_meas cutGate_iff)
open Cell.Redraw (prefixAt)
open Cell.IncrementSupply Cell.Competition

universe v

section Read

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T r : Time} {m : ℕ}

/-- The clock fields for which r is one of the last cuts with contact. -/
def lastFields (T r : Time) (m : ℕ) (a : ℤ) (h R : ℝ) : Set ClockField :=
  {x | (x,(r:ℝ) / X.α) ∈ lastTimes (X.physical T) m a (h / X.d) (R / X.α)}

lemma lastFields_meas (a : ℤ) (h R : ℝ) : MeasurableSet (lastFields X T r m a h R) :=
  measurable_prodMk_right (lastTimes_meas _ _ _ _ _)

/-- A contact lasts for a while, so no contact in measure is no contact at all. -/
lemma lastFields_iff (h0 : 0 < r) (hT : r < T) (hm : 1 ≤ m) (a : ℤ) (h R : ℝ) {ω : S}
    (hω : good (X.N ω)) : clocksOf X.N X.B ω ∈ lastFields X T r m a h R ↔
      ω ∈ lastTouches X T r m a h R := by
  have hy : (1:ℤ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < X.α := X.pos
  have pos {u : ℝ} : 0 < u / X.α ↔ 0 < u := div_pos_iff_of_pos_right hp
  have ins {u : ℝ} : u / X.α ∈ Ioo (0:ℝ) (X.physical T) ↔ u ∈ Ioo (0:ℝ) T := by
    rw [physical_cast X T.coe_nonneg, mem_Ioo, mem_Ioo, div_lt_div_iff_of_pos_right hp, pos]
  have hr : (r:ℝ) ∈ Ioo (0:ℝ) T := ⟨h0,hT⟩
  have hit {u : ℝ} (hu : u ∈ Ioo (0:ℝ) T) :
      (clocksOf X.N X.B ω,u / X.α) ∈ times (X.physical T) m a (h / X.d) ↔
        ω ∈ touches X T u m a h := times_iff hω hy (X.B ω) a _ (ins.2 hu)
  constructor
  · rintro ⟨h₁,h₂⟩
    have lasts {u : ℝ} (hu : u ∈ Ioo (0:ℝ) T) (huR : u < r - R)
        (hc : ω ∈ touches X T u m a h) : False := by
      have hu' := ins.2 hu
      have hst : X.physical u < X.physical T :=
        (Real.toNNReal_lt_iff_lt_coe hu'.1.le).2 hu'.2
      obtain ⟨w,hw,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
        (event_right (near_local (h / X.d)) hω hst (X.B ω) m a)
      have hw' : u / X.α < w := (Real.toNNReal_lt_iff_lt_coe hu'.1.le).1 hw
      have hR : u / X.α < r / X.α - R / X.α := by
        rw [← sub_div]; exact div_lt_div_of_pos_right huR hp
      have hl : u / X.α < min (w:ℝ) (min (X.physical T:ℝ) (r / X.α - R / X.α)) :=
        lt_min hw' (lt_min hu'.2 hR)
      have hv : 0 < volume (Ioo (u / X.α) (min (w:ℝ) (min (X.physical T:ℝ)
          (r / X.α - R / X.α)))) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hl)
      refine absurd (measure_mono_null (fun z hz => ?_) h₂) hv.ne'
      obtain ⟨g₁,g₂,g₃⟩ := lt_min_iff.1 hz.2 |>.imp_right lt_min_iff.1
      have z0 : 0 < z := hu'.1.trans hz.1
      have hz' : z.toNNReal ∈ Ioo (X.physical u) w :=
        ⟨(Real.toNNReal_lt_toNNReal_iff z0).2 hz.1,(Real.toNNReal_lt_iff_lt_coe z0.le).2 g₁⟩
      have hzT : z.toNNReal ≤ X.physical T := Real.toNNReal_le_iff_le_coe.2 g₂.le
      refine ⟨(times_iff hω hy (X.B ω) a _ ⟨z0,g₂⟩).2 ?_,g₃⟩
      have k := hs hz'
      rw [mem_ofPred_eq] at k
      exact (near_contact hω hzT _ _ _ _).1 (k.2 ((near_contact hω hst.le _ _ _ _).2 hc))
    have hrT : (r:ℝ) < T := hT
    have hc := (hit hr).1 h₁
    have hR : 0 ≤ R := by
      by_contra k
      exact lasts hr (by linarith) hc
    exact ⟨hc,fun u hu huR => lasts ⟨hu,by linarith⟩ huR⟩
  · rintro ⟨h₁,h₂⟩
    refine Cell.LastAge.mem_marked ((hit hr).2 h₁) fun w hw => ?_
    have e : w = w * X.α / X.α := by field_simp
    have hw' : w * X.α ∈ Ioo (0:ℝ) T := ins.1 (e ▸ hw.1)
    by_contra k
    refine h₂ (w * X.α) hw'.1 ?_ ((hit hw').1 (e ▸ hw))
    rw [not_le, ← sub_div, lt_div_iff₀ hp] at k
    exact k

/-- The path form of a last contact, at a point where the bridge holds. -/
lemma lastPath_touch {ω : S} (h : Read X ω) (hT : r < T) (a : ℤ) (b R : ℝ) (hR : 0 ≤ R)
    (hl : LastPath X.d (eClocks X ω) (sNoise X ω) T r m (X.d * a) b R) :
    ω ∈ lastTouches X T r m a b R := by
  have iff {u : Time} (hu : u ≤ T) : ω ∈ touches X T u m a b ↔
      PathContact X.d (eClocks X ω) (sNoise X ω) T u m (X.d * a) b := by
    change Contact _ _ _ _ _ _ _ ↔ _
    unfold Contact PathContact
    rw [near_same h hu, near_same h hu, ← cut_same h hu]
  refine ⟨(iff hT.le).2 hl.1,fun u h0 hu hc => ?_⟩
  have hu' : u.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2
    (by have : (r:ℝ) < T := hT; linarith)
  refine hl.2 u.toNNReal (Real.toNNReal_pos.2 h0) (by rwa [Real.coe_toNNReal _ h0.le])
    ((iff hu').1 ?_)
  rwa [Real.coe_toNNReal _ h0.le]

/-- With R negative the cut itself is one of the forbidden ones. -/
lemma lastPath_nonneg {d : ℝ} {n : Counts} {w : Noise} {p b R : ℝ} (h0 : 0 < r)
    (hl : LastPath d n w T r m p b R) : 0 ≤ R := by
  by_contra k
  exact hl.2 r h0 (by linarith) hl.1

/-- The clock fields whose change of colour at the cut r is at k. -/
def cutFields (T r : Time) (m : ℕ) (a k : ℤ) : Set ClockField :=
  prefixAt (X.physical r) ⁻¹' cutGate (X.physical T) (X.physical r) m a k

lemma cutFields_meas (a k : ℤ) : MeasurableSet (cutFields X T r m a k) :=
  Cell.restart_meas (fun _ => X.physical r) (cutGate_meas _ _ _ _ _)

lemma cutFields_disjoint (a : ℤ) : Pairwise (Function.onFun Disjoint (cutFields X T r m a)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hi hj => hij ?_
  obtain ⟨q,h₁,h₂⟩ := (Filter.Eventually.and hi hj).exists
  exact h₁.symm.trans h₂

end Read

/-- A slab below the cut r does not move the change of colour. -/
lemma cut_outside {d : ℝ} {n n' : Counts} {w w' : Noise} (hw : ∀ i, IsCadlag (w i))
    (hw' : ∀ i, IsCadlag (w' i)) {a b r T : Time} {x₀ : ℤ} {W : ℝ}
    (hs : SameOutside a b x₀ W n n' w w') (hb : b ≤ r) (hr : r ≤ T) (m : ℕ) (p : ℝ) :
    pathCut d n' w' T r m p = pathCut d n w T r m p := by
  have e (x i : ℤ) : pathRewards d n' w' r T x i = pathRewards d n w r T x i := by
    ext q
    refine exists_congr fun c => ⟨fun h => ?_,fun h => ?_⟩
    · exact NoiseRoute.same hw' hw
        (fun z v h₁ _ => (hs.1 z v (Or.inr (Or.inr (hb.trans_lt h₁)))).symm)
        (fun z s t h₁ h₂ _ => (hs.2 z s t h₂ (Or.inr (Or.inr (hb.trans h₁)))).symm) h hr le_rfl
    · exact NoiseRoute.same hw hw'
        (fun z v h₁ _ => hs.1 z v (Or.inr (Or.inr (hb.trans_lt h₁))))
        (fun z s t h₁ h₂ _ => hs.2 z s t h₂ (Or.inr (Or.inr (hb.trans h₁)))) h hr le_rfl
  have e' (x i : ℤ) : pathBest d n' w' r T x i = pathBest d n w r T x i := by
    unfold pathBest
    rw [e]
  unfold pathCut pathLeft
  simp only [e']

/-- For almost every pair, a win with the choice c at the cut k puts the redrawn field among the
fields with a last contact at r, for some allowance, and with the cut k. -/
lemma win_field {S : Type v} [MeasurableSpace S] (X : Diagram S) {T r : Time} (h0 : 0 < r)
    (hT : r < T) {m : ℕ} (hm : 1 ≤ m) (a : ℤ) (J : ℕ) (R : ℝ) (c : SlabChoice)
    (hc : c.low ≤ c.high) (hr : c.high ≤ r) (k : ℤ) :
    ∀ᵐ p ∂(X.law.prod X.law),
      pathCut X.d (eClocks X p.1) (sNoise X p.1) T r m (X.d * a) = k →
      SlabWins X T r m a J R c p.1 p.2 →
        swapField X (c.sites k) c.low c.high p ∈
          (⋃ j ∈ Finset.range J, lastFields X T r m a j R) ∩ cutFields X T r m a k := by
  have hy : (1:ℤ) ≤ m := by exact_mod_cast hm
  let Y := swapDiagram X (c.sites k) hc
  have hYl := (Bridge.stickyBridge (S × S) Y).1
  have hXl := (Bridge.stickyBridge S X).1
  have fst {q : S → Prop} (h : ∀ᵐ ω ∂X.law, q ω) : ∀ᵐ p ∂(X.law.prod X.law), q p.1 :=
    Measure.quasiMeasurePreserving_fst.ae h
  have hsw := swap_reads X (c.sites k) hc
  filter_upwards [swap_real X (c.sites k) hc, hsw, read_all Y, fst (Cell.search_event hXl.clocks),
    fst hXl.cadlag, Cell.search_event hYl.clocks, hYl.cadlag] with p hp hs hY g₁ c₁ g₂ c₂ hk hw
  obtain ⟨j,hj,hl⟩ := hw
  rw [hk] at hl
  have hl' : LastPath Y.d (eClocks Y p) (sNoise Y p) T r m (Y.d * a) j R := by
    rw [hs.1, hs.2]; exact hl
  have hR := lastPath_nonneg h0 hl'
  have field : clocksOf Y.N Y.B p = swapField X (c.sites k) c.low c.high p := hp.2
  constructor
  · refine mem_iUnion₂.2 ⟨j,Finset.mem_range.2 hj,?_⟩
    have h := (lastFields_iff Y h0 hT hm a j R hp.1).2 (lastPath_touch Y hY hT a j R hR hl')
    rwa [field] at h
  · have out : SameOutside c.low c.high (k + c.shift) c.width (eClocks X p.1) (eClocks Y p)
        (sNoise X p.1) (sNoise Y p) := by
      have g : Graphical.regular (swapCounts (slabSites (k + c.shift) c.width) c.low c.high
          (eClocks X p.1) (eClocks X p.2)) := by
        have := g₂.1.1
        rw [hs.1] at this
        exact this
      rw [hs.1, hs.2]
      exact swap_outside hc g₁.1.1 g (sNoise X p.1) (sNoise X p.2)
    have e := cut_outside (d := X.d) c₁ c₂ out hr hT.le m (X.d * a)
    have e' : cut (Y.N p) (marks (Y.B p)) (X.physical T) (X.physical r) m a = k :=
      (cut_same hY hT.le).trans (e.trans hk)
    have h := (cutGate_iff hp.1 (physical_mono X hT.le) hy (Y.B p) a k).2 e'
    change prefixAt (X.physical r) (clocksOf Y.N Y.B p) ∈ _ at h
    rwa [field] at h

/-- **The count.** -/
theorem cutSwapCount : CutSwapCount.{v} := by
  classical
  intro S _ X T r h0 hT m hm a C J R ε G hG
  let D := C.filter fun c => c.low ≤ c.high ∧ c.high ≤ r
  let L : Set ClockField := ⋃ j ∈ Finset.range J, lastFields X T r m a j R
  have mL : MeasurableSet L :=
    Finset.measurableSet_biUnion _ fun j _ => lastFields_meas X a j R
  let E : SlabChoice → ℤ → Set (S × S) := fun c k =>
    swapField X (c.sites k) c.low c.high ⁻¹' (L ∩ cutFields X T r m a k)
  have mE : ∀ c k, MeasurableSet (E c k) := fun c k =>
    swapField_meas X _ _ _ (mL.inter (cutFields_meas X a k))
  let f : S → ℝ≥0∞ := fun ω => ∑ c ∈ D, ∑' k : ℤ, X.law (Prod.mk ω ⁻¹' E c k)
  have hf : ∀ c, Measurable fun ω => ∑' k : ℤ, X.law (Prod.mk ω ⁻¹' E c k) := fun c =>
    Measurable.tsum fun k => measurable_measure_prodMk_left (mE c k)
  have win : ∀ᵐ ω ∂X.law, ∀ c ∈ D, ∀ k : ℤ, ∀ᵐ ω' ∂X.law,
      pathCut X.d (eClocks X ω) (sNoise X ω) T r m (X.d * a) = k →
        SlabWins X T r m a J R c ω ω' → (ω,ω') ∈ E c k := by
    refine (Finset.eventually_all D).2 fun c hc => ae_all_iff.2 fun k => ?_
    have h := (Finset.mem_filter.1 hc).2
    exact Measure.ae_ae_of_ae_prod (win_field X h0 hT hm a J R c h.1 h.2 k)
  have total : ∑' k : ℤ, X.law {ω | clocksOf X.N X.B ω ∈ L ∩ cutFields X T r m a k} ≤
      ∑ j ∈ Finset.range J, X.law (lastTouches X T r m a j R) := by
    have m₀ := clocks_meas X.clocks
    have e := measure_iUnion (μ := X.law)
      (f := fun k : ℤ => clocksOf X.N X.B ⁻¹' (L ∩ cutFields X T r m a k))
      (fun i j hij => ((cutFields_disjoint X a hij).mono inter_subset_right
        inter_subset_right).preimage (clocksOf X.N X.B))
      fun k => m₀ (mL.inter (cutFields_meas X a k))
    refine e.symm.trans_le ?_
    refine le_trans (measure_mono_ae ?_) (measure_biUnion_finset_le _ _)
    filter_upwards [Cell.search_event X.clocks.1] with ω hω h
    obtain ⟨k,hk⟩ := mem_iUnion.1 h
    obtain ⟨j,hj,h'⟩ := mem_iUnion₂.1 hk.1
    exact mem_iUnion₂.2 ⟨j,hj,(lastFields_iff X h0 hT hm a j R hω.1).1 h'⟩
  calc ε * X.law G ≤ ε * X.law {ω | ε ≤ f ω} := by
        refine mul_le_mul' le_rfl (measure_mono_ae ?_)
        filter_upwards [hG,win] with ω h h' hω
        obtain ⟨c,hc,h₁,h₂,h₃⟩ := h hω
        have hcD : c ∈ D := Finset.mem_filter.2 ⟨hc,h₁,h₂⟩
        refine (h₃.trans (measure_mono_ae ?_)).trans ((le_tsum
          (fun k : ℤ => X.law (Prod.mk ω ⁻¹' E c k))
          (pathCut X.d (eClocks X ω) (sNoise X ω) T r m (X.d * a))).trans
          (Finset.single_le_sum (f := fun c => ∑' k : ℤ, X.law (Prod.mk ω ⁻¹' E c k))
            (fun _ _ => bot_le) hcD))
        filter_upwards [h' c hcD _] with ω' g hg
        exact g rfl hg
    _ ≤ ∫⁻ ω, f ω ∂X.law :=
        mul_meas_ge_le_lintegral (Finset.measurable_sum _ fun c _ => hf c) ε
    _ = ∑ c ∈ D, ∑' k : ℤ, X.law {ω | clocksOf X.N X.B ω ∈ L ∩ cutFields X T r m a k} := by
        rw [lintegral_finsetSum _ fun c _ => hf c]
        refine Finset.sum_congr rfl fun c hc => ?_
        have h := (Finset.mem_filter.1 hc).2.1
        rw [lintegral_tsum fun k => (measurable_measure_prodMk_left (mE c k)).aemeasurable]
        refine tsum_congr fun k => ?_
        have ms := mL.inter (cutFields_meas X (T := T) (r := r) (m := m) a k)
        rw [← Measure.prod_apply (mE c k)]
        change (X.law.prod X.law) (swapField X (c.sites k) c.low c.high ⁻¹' _) = _
        rw [← Measure.map_apply (swapField_meas X _ _ _) ms, swapField_law X _ h,
          Measure.map_apply (clocks_meas X.clocks) ms]
        rfl
    _ ≤ ∑ _c ∈ D, ∑ j ∈ Finset.range J, X.law (lastTouches X T r m a j R) :=
        Finset.sum_le_sum fun _ _ => total
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul' (Nat.cast_le.2 (Finset.card_filter_le _ _)) le_rfl

end TetrominoDeposition.Mix
