/-
Le Chen. L:mix-n-g02 in one box: a change of colour whose wait
fails is counted by the insertion formula, on the field without the launch of the change.
Book, Chapter 19 (E:mix-n-g02-6, E:mix-n-g02-7).
-/
module

public import TetrominoDeposition.Mix.NearTieBoxGain
public import TetrominoDeposition.Cell.IncrementPricesShort

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical
open Cell Cell.IncrementPrices Cell.Competition

namespace NearTie

open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {b g : ℝ} {r s t Δ : Time} {y i : ℤ} {q : ℕ}
  {ω : Ω} {n : Counts} {M : Bits} {x : ClockField} {Λ : Finset ℤ}

/-- At time s the launches of x split into p.1 after s and p.2 before s; both sites at the cut are
near winners and the wait before s fails. -/
def failSplit (α : unitInterval) (Λ : Finset ℤ) (y : ℤ) (b g : ℝ) (Δ t : Time) (x : ClockField)
    (s : Time) (p : List SKey × List SKey) : Prop :=
  (listed x Λ t (p.1 ++ p.2) ∧ (∀ w ∈ p.1, s < tstamp x t w) ∧ ∀ w ∈ p.2, tstamp x t w < s) ∧
  closeWord y b g (sletters p.1) (sletters p.2) ∧
  failRead α Δ Λ (oldCut y b (sletters p.1)) (x,s)

def failTie (α : unitInterval) (Λ : Finset ℤ) (y : ℤ) (b g : ℝ) (Δ t : Time) (x : ClockField)
    (s : Time) : Prop := ∃ p, failSplit α Λ y b g Δ t x s p

/-- The same, when a launch at i can be the deleted one. -/
def failAt (α : unitInterval) (Λ : Finset ℤ) (y : ℤ) (b g : ℝ) (Δ t : Time) (i : ℤ)
    (x : ClockField) (s : Time) : Prop :=
  ∃ p, failSplit α Λ y b g Δ t x s p ∧
    (i = oldCut y b (sletters p.1) ∨ i = oldCut y b (sletters p.1) + 1)

lemma failSplit.unique {p p' : List SKey × List SKey} (h : failSplit α Λ y b g Δ t x s p)
    (h' : failSplit α Λ y b g Δ t x s p') : p = p' := by
  have e := h.1.1.unique h'.1.1
  have f : ∀ {p}, failSplit α Λ y b g Δ t x s p →
      (p.1 ++ p.2).filter (fun w => decide (s < tstamp x t w)) = p.1 := by
    intro p h
    rw [List.filter_append, List.filter_eq_self.2 fun w hw => decide_eq_true (h.1.2.1 w hw),
      List.filter_eq_nil_iff.2 fun w hw => by
        simpa using (h.1.2.2 w hw).le, List.append_nil]
  have e₁ : p.1 = p'.1 := by rw [← f h, ← f h', e]
  refine Prod.ext e₁ ?_
  rw [e₁] at e
  exact List.append_cancel_left e

lemma failSplit_set (α : unitInterval) (Λ : Finset ℤ) (y : ℤ) (b g : ℝ) (Δ t : Time)
    (p : List SKey × List SKey) :
    MeasurableSet {z : ClockField × Time | failSplit α Λ y b g Δ t z.1 z.2 p} := by
  have m : ∀ w, Measurable fun z : ClockField × Time => tstamp z.1 t w := fun w =>
    (tstamp_meas t w).comp measurable_fst
  have e : {z : ClockField × Time | failSplit α Λ y b g Δ t z.1 z.2 p} =
      (Prod.fst ⁻¹' {x | listed x Λ t (p.1 ++ p.2)} ∩
        ((⋂ w : {w // w ∈ p.1}, {z | z.2 < tstamp z.1 t w.1}) ∩
          ⋂ w : {w // w ∈ p.2}, {z | tstamp z.1 t w.1 < z.2})) ∩
      ({_z | closeWord y b g (sletters p.1) (sletters p.2)} ∩
        {z | failRead α Δ Λ (oldCut y b (sletters p.1)) z}) := by
    ext z
    simp only [failSplit, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter,
      Subtype.forall]
  rw [e]
  refine ((measurable_fst (listed_set Λ t _)).inter ((MeasurableSet.iInter fun w => ?_).inter
    (MeasurableSet.iInter fun w => ?_))).inter ((MeasurableSet.const _).inter
      (failRead_set α Δ Λ _))
  · exact measurableSet_lt measurable_snd (m w.1)
  · exact measurableSet_lt (m w.1) measurable_snd

lemma failTie_set (α : unitInterval) (Λ : Finset ℤ) (y : ℤ) (b g : ℝ) (Δ t : Time) :
    MeasurableSet {z : ClockField × Time | failTie α Λ y b g Δ t z.1 z.2} := by
  simp only [failTie, ofPred_exists]
  exact MeasurableSet.iUnion fun p => failSplit_set α Λ y b g Δ t p

lemma failAt_set (α : unitInterval) (Λ : Finset ℤ) (y : ℤ) (b g : ℝ) (Δ t : Time) (i : ℤ) :
    MeasurableSet {z : ClockField × Time | failAt α Λ y b g Δ t i z.1 z.2} := by
  simp only [failAt, ofPred_exists]
  exact MeasurableSet.iUnion fun p =>
    (failSplit_set α Λ y b g Δ t p).inter (MeasurableSet.const _)

/-- At most two sites can carry the deleted launch. -/
lemma failAt_two (x : ClockField) (s : Time) (I : Finset ℤ) :
    ∑ i ∈ I, (if failAt α Λ y b g Δ t i x s then (1:ℝ≥0∞) else 0) ≤
      2 * if failTie α Λ y b g Δ t x s then 1 else 0 := by
  by_cases h : failTie α Λ y b g Δ t x s
  · have hT := h
    obtain ⟨p,hp⟩ := h
    let k := oldCut y b (sletters p.1)
    have hs : ∀ i, failAt α Λ y b g Δ t i x s → i ∈ ({k,k+1} : Finset ℤ) := by
      rintro i ⟨p',hp',hi⟩
      rw [← hp.unique hp'] at hi
      simpa [k] using hi
    rw [ite_eq_left hT, mul_one, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_one]
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t:={k,k+1})
      fun i hi => hs i (Finset.mem_filter.1 hi).2)) ?_
    exact_mod_cast Finset.card_le_two
  · have : ∀ i ∈ I, (if failAt α Λ y b g Δ t i x s then (1:ℝ≥0∞) else 0) = 0 := fun i _ =>
      ite_eq_right fun ⟨p,hp,_⟩ => h ⟨p,hp⟩
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
    exact bot_le

/-- A change with a failed wait becomes `failAt` when its launch is deleted. -/
lemma change_deleted (hn : regular n) (hy : 1 ≤ y) {p : Split} (h : isChange Λ y b g r t n M p)
    (hf : failRead α Δ Λ (oldCut y b (letters M p.1)) (without n M t p.2.1)) :
    p.2.1.1 ∈ Λ ∧ ∃ k < fieldOf n M (p.2.1.1,true) t,
      r < point (fieldOf n M) (p.2.1.1,true) t k ∧
      failAt α Λ y b g Δ t p.2.1.1 (removeAt (p.2.1.1,true)
        (point (fieldOf n M) (p.2.1.1,true) t k) (fieldOf n M))
        (point (fieldOf n M) (p.2.1.1,true) t k) := by
  have he : M p.2.1 = true := (h.2.1.1.contact hy).1
  have hi : p.2.1.1 = oldCut y b (letters M p.1) ∨ p.2.1.1 = oldCut y b (letters M p.1) + 1 :=
    (h.2.1.1.near hy).1
  have hc := h.2.1.1.dropped hy h.2.1.2
  have hz := (h.1.1 p.2.1).1 (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨hk,hu⟩ := streamKey_spec hn M hz.2.2
  have ew : (streamKey n M t p.2.1).1 = (p.2.1.1,true) := Prod.ext rfl he
  have hl := listed_of_schedule hn M h.1
  rw [List.map_append, List.map_cons] at hl
  generalize streamKey n M t p.2.1 = w₀ at hk hu ew hl
  obtain ⟨g',k⟩ := w₀
  obtain rfl : g' = (p.2.1.1,true) := ew
  rw [show (p.2.1.1,M p.2.1) = (p.2.1.1,true) from Prod.ext rfl he] at hk
  have hu' : point (fieldOf n M) (p.2.1.1,true) t k = stamp n t p.2.1 := hu
  have hreg : regular (fun j => fieldOf n M (j,true)) := ((decomposition n hn M).2 true).1
  have h₀ : ∀ v, stamp n t p.2.1 ≤ v ↔ k < fieldOf n M (p.2.1.1,true) v := fun v => by
    rw [← hu']; exact point_le_iff (p:=(p.2.1.1,true)) hreg hk
  have hpw := List.pairwise_append.1 hl.2
  have hpV := List.pairwise_cons.1 hpw.2.1
  have hUs : ∀ w ∈ p.1.map (streamKey n M t), stamp n t p.2.1 < tstamp (fieldOf n M) t w :=
    fun w hw => hu ▸ hpw.2.2 w hw _ List.mem_cons_self
  have hVs : ∀ w ∈ p.2.2.map (streamKey n M t), tstamp (fieldOf n M) t w < stamp n t p.2.1 :=
    fun w hw => hu ▸ hpV.1 w hw
  have keep : ∀ w, tstamp (fieldOf n M) t w ≠ stamp n t p.2.1 →
      tstamp (removeAt (p.2.1.1,true) (stamp n t p.2.1) (fieldOf n M)) t
        (shiftKey ((p.2.1.1,true),k) w) = tstamp (fieldOf n M) t w := fun w hw =>
    tstamp_remove (w₀ := ((p.2.1.1,true),k)) h₀ fun e => hw (by rw [e, hu])
  refine ⟨hz.1,k,hk,by rw [hu']; exact h.2.2,?_⟩
  rw [hu']
  refine ⟨((p.1.map (streamKey n M t)).map (shiftKey ((p.2.1.1,true),k)),
    (p.2.2.map (streamKey n M t)).map (shiftKey ((p.2.1.1,true),k))),
      ⟨⟨listed_remove (w₀ := ((p.2.1.1,true),k)) h₀ hl,?_,?_⟩,?_,?_⟩,?_⟩
  · intro w' hw'
    obtain ⟨w,hw,rfl⟩ := List.mem_map.1 hw'
    rw [keep w (hUs w hw).ne']
    exact hUs w hw
  · intro w' hw'
    obtain ⟨w,hw,rfl⟩ := List.mem_map.1 hw'
    rw [keep w (hVs w hw).ne]
    exact hVs w hw
  · dsimp only
    rw [sletters_shift, sletters_shift, sletters_key, sletters_key]; exact hc
  · dsimp only
    rw [sletters_shift, sletters_key]; exact hf
  · dsimp only
    rw [sletters_shift, sletters_key]; exact hi

omit [MeasurableSpace Ω] in
/-- The change and its failed wait on the box rows are those of the model. -/
lemma fail_model (h : boxRows N B q ω ∈ failSet α Δ q y b g r t) : ∃ p,
    isChange (Finset.Icc (-q : ℤ) q) y b g r t (N ω) (B ω) p ∧
      failRead α Δ (Finset.Icc (-q : ℤ) q) (oldCut y b (letters (B ω) p.1))
        (without (N ω) (B ω) t p.2.1) := by
  obtain ⟨p,ht,hf⟩ := h
  obtain ⟨g0,eU0,es⟩ := ht.congr (n':=N ω) (B':=B ω) (fun i hi => fill_count hi)
    (fun k hk => fill_mark hk)
  refine ⟨p,g0,?_⟩
  rw [eU0, without, es] at hf
  refine (failRead_congr (fun p' hp' => ?_) _).1 hf
  funext v
  simp only [removeAt, fill_field hp']

/-- E:mix-n-g02-6 in one box: the changes with a failed wait. -/
theorem fail_price (h : MarkedClocks α P N B) (hy : 1 ≤ y) (q : ℕ) (b g : ℝ) (Δ r t : Time) :
    P {ω | boxRows N B q ω ∈ failSet α Δ q y b g r t} ≤
      2 * ENNReal.ofReal α * ∫⁻ s in Ioc (r:ℝ) (t:ℝ),
        P {ω | failTie α (Finset.Icc (-q : ℤ) q) y b g Δ t (fieldOf (N ω) (B ω)) s.toNNReal} := by
  let Λ := Finset.Icc (-q : ℤ) q
  let X := fun ω => fieldOf (N ω) (B ω)
  have mX : Measurable X := clocks_meas h
  let F : ℤ → ClockField × Time → ℝ≥0∞ := fun i z =>
    if r < z.2 ∧ failAt α Λ y b g Δ t i (removeAt (i,true) z.2 z.1) z.2 then 1 else 0
  have mF : ∀ i, Measurable (F i) := fun i => by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (((remove_meas (i,true)).prodMk measurable_snd) (failAt_set α Λ y b g Δ t i))
  have h₁ : P {ω | boxRows N B q ω ∈ failSet α Δ q y b g r t} ≤
      ∑ i ∈ Λ, ∫⁻ ω, ∑ k ∈ Finset.range (X ω (i,true) t),
        F i (X ω,point (X ω) (i,true) t k) ∂P := by
    have hm : MeasurableSet {ω | boxRows N B q ω ∈ failSet α Δ q y b g r t} :=
      boxRows_meas h q (failSet_meas α Δ q y b g r t)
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
    by_cases hx : ω ∈ {ω | boxRows N B q ω ∈ failSet α Δ q y b g r t}
    · rw [indicator_of_mem hx]
      obtain ⟨p,hp,hs⟩ := fail_model hx
      obtain ⟨hi,k,hk,hr,hw⟩ := change_deleted hω.1 hy hp hs
      have one : F p.2.1.1 (X ω,point (X ω) (p.2.1.1,true) t k) = 1 := ite_eq_left ⟨hr,hw⟩
      refine le_trans ?_ (Finset.single_le_sum (f:=fun i => ∑ k ∈ Finset.range (X ω (i,true) t),
        F i (X ω,point (X ω) (i,true) t k)) (fun _ _ => bot_le) hi)
      refine le_trans ?_ (Finset.single_le_sum (f:=fun k =>
        F p.2.1.1 (X ω,point (X ω) (p.2.1.1,true) t k)) (fun _ _ => bot_le) (Finset.mem_range.2 hk))
      exact one.ge
    · rw [indicator_of_notMem hx]; exact bot_le
  let G : ℤ → ℝ → ℝ≥0∞ := fun i s => ∫⁻ ω,
    (if failAt α Λ y b g Δ t i (X ω) s.toNNReal then (1:ℝ≥0∞) else 0) ∂P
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
      if failAt α Λ y b g Δ t i (X z.2) z.1.toNNReal then (1:ℝ≥0∞) else 0) ?_
    exact Measurable.ite (mW (failAt_set α Λ y b g Δ t i)) measurable_const measurable_const
  refine h₁.trans ((Finset.sum_le_sum h₂).trans ?_)
  rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun i _ => mG i, mul_comm (2:ℝ≥0∞), mul_assoc,
    ← lintegral_const_mul' (2:ℝ≥0∞) _ (by simp)]
  refine mul_le_mul' le_rfl (lintegral_mono fun s => ?_)
  have mA : ∀ i, Measurable fun ω =>
      if failAt α Λ y b g Δ t i (X ω) s.toNNReal then (1:ℝ≥0∞) else 0 := fun i =>
    Measurable.ite ((mX.prodMk measurable_const) (failAt_set α Λ y b g Δ t i))
      measurable_const measurable_const
  have mT : MeasurableSet {ω | failTie α Λ y b g Δ t (X ω) s.toNNReal} :=
    (mX.prodMk measurable_const) (failTie_set α Λ y b g Δ t)
  calc ∑ i ∈ Λ, G i s = ∫⁻ ω, ∑ i ∈ Λ,
        (if failAt α Λ y b g Δ t i (X ω) s.toNNReal then (1:ℝ≥0∞) else 0) ∂P :=
        (lintegral_finsetSum _ fun i _ => mA i).symm
    _ ≤ ∫⁻ ω, 2 * (if failTie α Λ y b g Δ t (X ω) s.toNNReal then 1 else 0) ∂P :=
        lintegral_mono fun ω => failAt_two (X ω) s.toNNReal Λ
    _ = 2 * P {ω | failTie α Λ y b g Δ t (X ω) s.toNNReal} := by
        rw [lintegral_const_mul' _ _ (by simp), ← lintegral_indicator_one mT]
        rfl

end NearTie

end TetrominoDeposition.Mix
