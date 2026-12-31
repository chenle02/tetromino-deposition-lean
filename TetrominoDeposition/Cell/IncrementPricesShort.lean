/-
Le Chen. The wait count, part 3: the probability of a short wait is at most 2α times the time
at which the field without the launch has the two equal boundary scores and a launch nearby.
Book, Chapter 15 (E:fixed-necessary, E:fixed-wait-cost), in one box.
-/
module

public import TetrominoDeposition.Cell.IncrementPricesDelete

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open IncrementPrices
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {n : Counts} {b : Bits}
  {r s t Δ : Time} {y a i : ℤ} {q : ℕ} {x : ClockField} {Λ : Finset ℤ}

/-- The cut of the race over the launches U. -/
def cutOf (y a : ℤ) (U : List SKey) : ℤ := (ordinaryRun y ((a:ℝ)-0*y) (sletters U)).cut

/-- At time s the launches of x split into U after s and V before s; the two
boundary sites satisfy E:fixed-necessary, and one of the sites k, k+1, k+2
has a launch in (s-Δ, s). -/
def splitTie (Λ : Finset ℤ) (y a : ℤ) (Δ t : Time) (x : ClockField) (s : Time)
    (p : List SKey × List SKey) : Prop :=
  (listed x Λ t (p.1 ++ p.2) ∧ (∀ w ∈ p.1, s < tstamp x t w) ∧ ∀ w ∈ p.2, tstamp x t w < s) ∧
  nearTie y a (sletters p.1) (sletters p.2) ∧
  ∃ w ∈ p.2, (w.1.1 = cutOf y a p.1 ∨ w.1.1 = cutOf y a p.1 + 1 ∨ w.1.1 = cutOf y a p.1 + 2) ∧
    s - Δ < tstamp x t w

/-- E:fixed-necessary with D_r(Δ), at time s. -/
def waitTie (Λ : Finset ℤ) (y a : ℤ) (Δ t : Time) (x : ClockField) (s : Time) : Prop :=
  ∃ p, splitTie Λ y a Δ t x s p

/-- The same, when a launch at i can be the deleted one. -/
def waitAt (Λ : Finset ℤ) (y a : ℤ) (Δ t : Time) (i : ℤ) (x : ClockField) (s : Time) : Prop :=
  ∃ p, splitTie Λ y a Δ t x s p ∧ (i = cutOf y a p.1 ∨ i = cutOf y a p.1 + 1)

lemma splitTie.unique {p p' : List SKey × List SKey} (h : splitTie Λ y a Δ t x s p)
    (h' : splitTie Λ y a Δ t x s p') : p = p' := by
  have e := h.1.1.unique h'.1.1
  have f : ∀ {p}, splitTie Λ y a Δ t x s p →
      (p.1 ++ p.2).filter (fun w => decide (s < tstamp x t w)) = p.1 := by
    intro p h
    rw [List.filter_append, List.filter_eq_self.2 fun w hw => decide_eq_true (h.1.2.1 w hw),
      List.filter_eq_nil_iff.2 fun w hw => by
        simpa using (h.1.2.2 w hw).le, List.append_nil]
  have e₁ : p.1 = p'.1 := by rw [← f h, ← f h', e]
  refine Prod.ext e₁ ?_
  rw [e₁] at e
  exact List.append_cancel_left e

/-! ### Measurability -/

lemma splitTie_set (Λ : Finset ℤ) (y a : ℤ) (Δ t : Time) (p : List SKey × List SKey) :
    MeasurableSet {z : ClockField × Time | splitTie Λ y a Δ t z.1 z.2 p} := by
  have m : ∀ w, Measurable fun z : ClockField × Time => tstamp z.1 t w := fun w =>
    (tstamp_meas t w).comp measurable_fst
  have e : {z : ClockField × Time | splitTie Λ y a Δ t z.1 z.2 p} =
      (Prod.fst ⁻¹' {x | listed x Λ t (p.1 ++ p.2)} ∩
        ((⋂ w : {w // w ∈ p.1}, {z | z.2 < tstamp z.1 t w.1}) ∩
          ⋂ w : {w // w ∈ p.2}, {z | tstamp z.1 t w.1 < z.2})) ∩
      ({_z | nearTie y a (sletters p.1) (sletters p.2)} ∩
        ⋃ w : {w // w ∈ p.2}, {_z | w.1.1.1 = cutOf y a p.1 ∨ w.1.1.1 = cutOf y a p.1 + 1 ∨
          w.1.1.1 = cutOf y a p.1 + 2} ∩ {z | z.2 - Δ < tstamp z.1 t w.1}) := by
    ext z
    simp only [splitTie, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, mem_iUnion,
      Subtype.forall, Subtype.exists, exists_prop]
  rw [e]
  refine ((measurable_fst (listed_set Λ t _)).inter ((MeasurableSet.iInter fun w => ?_).inter
    (MeasurableSet.iInter fun w => ?_))).inter ((MeasurableSet.const _).inter
      (MeasurableSet.iUnion fun w => (MeasurableSet.const _).inter ?_))
  · exact measurableSet_lt measurable_snd (m w.1)
  · exact measurableSet_lt (m w.1) measurable_snd
  · exact measurableSet_lt (measurable_snd.sub_const Δ) (m w.1)

lemma waitTie_set (Λ : Finset ℤ) (y a : ℤ) (Δ t : Time) :
    MeasurableSet {z : ClockField × Time | waitTie Λ y a Δ t z.1 z.2} := by
  simp only [waitTie, ofPred_exists]
  exact MeasurableSet.iUnion fun p => splitTie_set Λ y a Δ t p

lemma waitAt_set (Λ : Finset ℤ) (y a : ℤ) (Δ t : Time) (i : ℤ) :
    MeasurableSet {z : ClockField × Time | waitAt Λ y a Δ t i z.1 z.2} := by
  simp only [waitAt, ofPred_exists]
  exact MeasurableSet.iUnion fun p => (splitTie_set Λ y a Δ t p).inter (MeasurableSet.const _)

/-! ### At most two sites -/

lemma waitAt_two (x : ClockField) (s : Time) (I : Finset ℤ) :
    ∑ i ∈ I, (if waitAt Λ y a Δ t i x s then (1:ℝ≥0∞) else 0) ≤
      2 * if waitTie Λ y a Δ t x s then 1 else 0 := by
  by_cases h : waitTie Λ y a Δ t x s
  · obtain ⟨p,hp⟩ := h
    have hs : ∀ i, waitAt Λ y a Δ t i x s → i ∈ ({cutOf y a p.1,cutOf y a p.1 + 1} : Finset ℤ) := by
      rintro i ⟨p',hp',hi⟩
      rw [← hp.unique hp'] at hi
      simpa using hi
    have hT : waitTie Λ y a Δ t x s := ⟨p,hp⟩
    rw [ite_eq_left hT, mul_one, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_one]
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t:={cutOf y a p.1,cutOf y a p.1 + 1})
      fun i hi => hs i (Finset.mem_filter.1 hi).2)) ?_
    exact_mod_cast Finset.card_le_two
  · have : ∀ i ∈ I, (if waitAt Λ y a Δ t i x s then (1:ℝ≥0∞) else 0) = 0 := fun i _ =>
      ite_eq_right fun ⟨p,hp,_⟩ => h ⟨p,hp⟩
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
    exact bot_le

/-! ### Deleting the turning launch -/

/-- Deleting the launch w₀ at time u from a list gives a split at u. -/
lemma deleted_split {U V : List SKey} {w₀ : SKey} {u : Time} (hu : tstamp x t w₀ = u)
    (h₀ : ∀ v, u ≤ v ↔ w₀.2 < x w₀.1 v) (hl : listed x Λ t (U ++ w₀::V))
    (hnear : nearTie y a (sletters U) (sletters V))
    (hs : ∃ w ∈ V, (w.1.1 = cutOf y a U ∨ w.1.1 = cutOf y a U + 1 ∨ w.1.1 = cutOf y a U + 2) ∧
      u - Δ < tstamp x t w) :
    splitTie Λ y a Δ t (removeAt w₀.1 u x) u (U.map (shiftKey w₀),V.map (shiftKey w₀)) := by
  have hpw := List.pairwise_append.1 hl.2
  have hpV := List.pairwise_cons.1 hpw.2.1
  have hUs : ∀ w ∈ U, u < tstamp x t w := fun w hw => hu ▸ hpw.2.2 w hw _ List.mem_cons_self
  have hVs : ∀ w ∈ V, tstamp x t w < u := fun w hw => hu ▸ hpV.1 w hw
  have keep : ∀ w, tstamp x t w ≠ u →
      tstamp (removeAt w₀.1 u x) t (shiftKey w₀ w) = tstamp x t w := fun w hw =>
    tstamp_remove h₀ fun e => hw (by rw [e, hu])
  have ecut : cutOf y a (U.map (shiftKey w₀)) = cutOf y a U := by
    rw [cutOf, cutOf, sletters_shift]
  refine ⟨⟨listed_remove h₀ hl,?_,?_⟩,?_,?_⟩
  · intro w' hw'
    obtain ⟨w,hw,rfl⟩ := List.mem_map.1 hw'
    rw [keep w (hUs w hw).ne']
    exact hUs w hw
  · intro w' hw'
    obtain ⟨w,hw,rfl⟩ := List.mem_map.1 hw'
    rw [keep w (hVs w hw).ne]
    exact hVs w hw
  · rw [sletters_shift, sletters_shift]; exact hnear
  · obtain ⟨w,hw,h₁,h₂⟩ := hs
    refine ⟨shiftKey w₀ w,List.mem_map.2 ⟨w,hw,rfl⟩,?_,?_⟩
    · rw [shiftKey_tag, ecut]; exact h₁
    · rw [keep w (hVs w hw).ne]; exact h₂

/-- A turn with a short wait becomes `waitAt` when its launch is deleted. -/
lemma turn_deleted (hn : regular n) (hy : 1 ≤ y) {p : Split} (h : isTurn Λ y a r t n b p)
    (hs : shortWait y a Δ t n b p) :
    p.2.1.1 ∈ Λ ∧ ∃ k < fieldOf n b (p.2.1.1,true) t,
      r < point (fieldOf n b) (p.2.1.1,true) t k ∧
      waitAt Λ y a Δ t p.2.1.1 (removeAt (p.2.1.1,true)
        (point (fieldOf n b) (p.2.1.1,true) t k) (fieldOf n b))
        (point (fieldOf n b) (p.2.1.1,true) t k) := by
  obtain ⟨he,hi,hc,hnear⟩ := turn_dropped hy h.2.1.1 h.2.1.2
  have hz := (h.1.1 p.2.1).1 (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨hk,hu⟩ := streamKey_spec hn b hz.2.2
  have ew : (streamKey n b t p.2.1).1 = (p.2.1.1,true) := Prod.ext rfl he
  have hl := listed_of_schedule hn b h.1
  rw [List.map_append, List.map_cons] at hl
  generalize streamKey n b t p.2.1 = w₀ at hk hu ew hl
  obtain ⟨g,k⟩ := w₀
  obtain rfl : g = (p.2.1.1,true) := ew
  rw [show (p.2.1.1,b p.2.1) = (p.2.1.1,true) from Prod.ext rfl he] at hk
  have hu' : point (fieldOf n b) (p.2.1.1,true) t k = stamp n t p.2.1 := hu
  have hreg : regular (fun j => fieldOf n b (j,true)) := ((decomposition n hn b).2 true).1
  have h₀ : ∀ v, point (fieldOf n b) (p.2.1.1,true) t k ≤ v ↔
      k < fieldOf n b (p.2.1.1,true) v := fun v => point_le_iff (p:=(p.2.1.1,true)) hreg hk
  have ecut : cutOf y a (p.1.map (streamKey n b t)) =
      (ordinaryRun y ((a:ℝ)-0*y) (letters b p.1)).cut := by rw [cutOf, sletters_key]
  refine ⟨hz.1,k,hk,by rw [hu']; exact h.2.2,_,deleted_split (w₀:=((p.2.1.1,true),k)) rfl h₀ hl
    (by rw [sletters_key, sletters_key]; exact hnear) ?_,?_⟩
  · obtain ⟨z,hzV,hsite,htime⟩ := hs
    have hzn := ((h.1.1 z).1 (List.mem_append_right _ (List.mem_cons_of_mem _ hzV))).2.2
    refine ⟨streamKey n b t z,List.mem_map.2 ⟨z,hzV,rfl⟩,?_,?_⟩
    · change z.1 = _ ∨ z.1 = _ ∨ z.1 = _
      rw [ecut]
      simp only [turnCut] at hsite
      omega
    · rw [(streamKey_spec hn b hzn).2, hu']; exact htime
  · have : cutOf y a ((p.1.map (streamKey n b t)).map (shiftKey ((p.2.1.1,true),k))) =
        cutOf y a (p.1.map (streamKey n b t)) := by rw [cutOf, cutOf, sletters_shift]
    change p.2.1.1 = cutOf y a _ ∨ p.2.1.1 = cutOf y a _ + 1
    rw [this, ecut]; exact hi

/-! ### The insertion formula -/

/-- E:fixed-wait-cost at one price and in one box. -/
theorem short_price (h : MarkedClocks α P N B) (hy : 1 ≤ y) (q : ℕ) (a : ℤ) (Δ r t : Time) :
    P {ω | boxRows N B q ω ∈ shortSet q y a Δ r t} ≤
      2 * ENNReal.ofReal α * ∫⁻ s in Ioc (r:ℝ) (t:ℝ),
        P {ω | waitTie (Finset.Icc (-q : ℤ) q) y a Δ t (fieldOf (N ω) (B ω)) s.toNNReal} := by
  let Λ := Finset.Icc (-q : ℤ) q
  let X := fun ω => fieldOf (N ω) (B ω)
  have mX : Measurable X := clocks_meas h
  let F : ℤ → ClockField × Time → ℝ≥0∞ := fun i z =>
    if r < z.2 ∧ waitAt Λ y a Δ t i (removeAt (i,true) z.2 z.1) z.2 then 1 else 0
  have mF : ∀ i, Measurable (F i) := fun i => by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (((remove_meas (i,true)).prodMk measurable_snd) (waitAt_set Λ y a Δ t i))
  -- each field with a short wait is counted at its turning launch
  have h₁ : P {ω | boxRows N B q ω ∈ shortSet q y a Δ r t} ≤
      ∑ i ∈ Λ, ∫⁻ ω, ∑ k ∈ Finset.range (X ω (i,true) t), F i (X ω,point (X ω) (i,true) t k) ∂P := by
    have hm : MeasurableSet {ω | boxRows N B q ω ∈ shortSet q y a Δ r t} :=
      boxRows_meas h q (shortSet_meas q y a Δ r t)
    have hsum : ∀ i, AEMeasurable (fun ω => ∑ k ∈ Finset.range (X ω (i,true) t),
        F i (X ω,point (X ω) (i,true) t k)) P := by
      intro i
      have hc : Measurable fun ω => X ω (i,true) t :=
        (measurable_pi_apply t).comp ((measurable_pi_apply (i,true)).comp mX)
      have hg : Measurable fun z : Ω × ℕ => ∑ k ∈ Finset.range z.2,
          F i (X z.1,point (X z.1) (i,true) t k) :=
        measurable_from_prod_countable_left fun j => by
          change Measurable fun ω => ∑ k ∈ Finset.range j, F i (X ω,point (X ω) (i,true) t k)
          exact Finset.measurable_sum _ fun k _ =>
            (mF i).comp (mX.prodMk ((point_meas (i,true) t k).comp mX))
      exact (hg.comp (measurable_id.prodMk hc)).aemeasurable
    rw [← lintegral_finsetSum' _ fun i _ => hsum i, ← lintegral_indicator_one hm]
    refine lintegral_mono_ae ?_
    filter_upwards [(depth_and_good h.1).2] with ω hω
    by_cases hx : ω ∈ {ω | boxRows N B q ω ∈ shortSet q y a Δ r t}
    · rw [indicator_of_mem hx]
      obtain ⟨p,hp,hs⟩ := hx
      obtain ⟨g,ecut⟩ := hp.congr (n':=N ω) (B':=B ω) (fun i hi => fill_count hi)
        (fun k hk => fill_mark hk)
      have hs' : shortWait y a Δ t (N ω) (B ω) p := by
        obtain ⟨w,hw,h₁,h₂⟩ := hs
        rw [ecut] at h₁
        rw [stamp_congr (fill_count hp.sites.2.1),
          stamp_congr (fill_count (hp.sites.2.2 w hw))] at h₂
        exact ⟨w,hw,h₁,h₂⟩
      obtain ⟨hi,k,hk,hr,hw⟩ := turn_deleted hω.1 hy g hs'
      have one : F p.2.1.1 (X ω,point (X ω) (p.2.1.1,true) t k) = 1 := ite_eq_left ⟨hr,hw⟩
      refine le_trans ?_ (Finset.single_le_sum (f:=fun i => ∑ k ∈ Finset.range (X ω (i,true) t),
        F i (X ω,point (X ω) (i,true) t k)) (fun _ _ => bot_le) hi)
      refine le_trans ?_ (Finset.single_le_sum (f:=fun k =>
        F p.2.1.1 (X ω,point (X ω) (p.2.1.1,true) t k)) (fun _ _ => bot_le) (Finset.mem_range.2 hk))
      exact one.ge
    · rw [indicator_of_notMem hx]; exact bot_le
  -- insertion, and deletion of the inserted launch
  let G : ℤ → ℝ → ℝ≥0∞ := fun i s => ∫⁻ ω,
    (if waitAt Λ y a Δ t i (X ω) s.toNNReal then (1:ℝ≥0∞) else 0) ∂P
  have hα : ((intensity α true : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal α := by
    rw [intensity, ite_eq_left rfl, ENNReal.ofReal, Real.toNNReal_of_nonneg α.2.1]
    rfl
  have h₂ : ∀ i ∈ Λ, (∫⁻ ω, ∑ k ∈ Finset.range (X ω (i,true) t),
      F i (X ω,point (X ω) (i,true) t k) ∂P) ≤
        ENNReal.ofReal α * ∫⁻ s in Ioc (r:ℝ) (t:ℝ), G i s := by
    intro i _
    rw [(insertion α Ω P N B h (i,true) t).2 (F i) (mF i)]
    change ((intensity α true : ℝ≥0) : ℝ≥0∞) * _ ≤ _
    rw [hα]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ Ioc (0:ℝ) t
    · rw [indicator_of_mem hs]
      by_cases hrs : (r:ℝ) < s
      · rw [indicator_of_mem (show s ∈ Ioc (r:ℝ) t from ⟨hrs,hs.2⟩)]
        refine lintegral_mono fun ω => ?_
        simp only [F, remove_insert]
        split_ifs with g₁ g₂ g₂
        · exact le_rfl
        · exact absurd g₁.2 g₂
        · exact bot_le
        · exact le_rfl
      · rw [indicator_of_notMem fun g : s ∈ Ioc (r:ℝ) t => hrs g.1]
        refine le_of_eq ((lintegral_congr fun ω => ?_).trans lintegral_zero)
        refine ite_eq_right fun g => hrs ?_
        exact (Real.lt_toNNReal_iff_coe_lt).1 g.1
    · rw [indicator_of_notMem hs]; exact bot_le
  have mW : Measurable fun z : ℝ × Ω => (X z.2,z.1.toNNReal) :=
    (mX.comp measurable_snd).prodMk (measurable_real_toNNReal.comp measurable_fst)
  have mG : ∀ i, Measurable (G i) := fun i => by
    refine Measurable.lintegral_prod_right' (f:=fun z : ℝ × Ω =>
      if waitAt Λ y a Δ t i (X z.2) z.1.toNNReal then (1:ℝ≥0∞) else 0) ?_
    exact Measurable.ite (mW (waitAt_set Λ y a Δ t i)) measurable_const measurable_const
  refine h₁.trans ((Finset.sum_le_sum h₂).trans ?_)
  rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun i _ => mG i, mul_comm (2:ℝ≥0∞), mul_assoc,
    ← lintegral_const_mul' (2:ℝ≥0∞) _ (by simp)]
  refine mul_le_mul' le_rfl (lintegral_mono fun s => ?_)
  have mA : ∀ i, Measurable fun ω => if waitAt Λ y a Δ t i (X ω) s.toNNReal then (1:ℝ≥0∞) else 0 :=
    fun i => Measurable.ite ((mX.prodMk measurable_const) (waitAt_set Λ y a Δ t i))
      measurable_const measurable_const
  have mT : MeasurableSet {ω | waitTie Λ y a Δ t (X ω) s.toNNReal} :=
    (mX.prodMk measurable_const) (waitTie_set Λ y a Δ t)
  calc ∑ i ∈ Λ, G i s = ∫⁻ ω, ∑ i ∈ Λ,
        (if waitAt Λ y a Δ t i (X ω) s.toNNReal then (1:ℝ≥0∞) else 0) ∂P :=
        (lintegral_finsetSum _ fun i _ => mA i).symm
    _ ≤ ∫⁻ ω, 2 * (if waitTie Λ y a Δ t (X ω) s.toNNReal then 1 else 0) ∂P :=
        lintegral_mono fun ω => waitAt_two (X ω) s.toNNReal Λ
    _ = 2 * P {ω | waitTie Λ y a Δ t (X ω) s.toNNReal} := by
        rw [lintegral_const_mul' _ _ (by simp), ← lintegral_indicator_one mT]
        rfl

/-- E:fixed-wait-cost summed over all integer prices, in one box. -/
theorem short_sum (h : MarkedClocks α P N B) (hy : 1 ≤ y) (q : ℕ) (Δ r t : Time) :
    ∑' a : ℤ, P {ω | boxRows N B q ω ∈ shortSet q y a Δ r t} ≤
      2 * ENNReal.ofReal α * ∑' a : ℤ, ∫⁻ s in Ioc (r:ℝ) (t:ℝ),
        P {ω | waitTie (Finset.Icc (-q : ℤ) q) y a Δ t (fieldOf (N ω) (B ω)) s.toNNReal} := by
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun a => short_price h hy q a Δ r t

end Competition

end TetrominoDeposition.Cell
