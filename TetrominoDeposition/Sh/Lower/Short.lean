/-
Le Chen. The switch costs at most twice the short-wait integral. The deletion and
insertion calculation follows Cell.IncrementPricesShort. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Lower.Dropped
public import TetrominoDeposition.Sh.Lower.Delete

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.Lower

open Graphical Cell
open Cell.Competition (SKey listed sletters tstamp tstamp_meas listed_set removeAt
  shiftKey tstamp_remove listed_remove sletters_shift shiftKey_tag Split streamKey
  listed_of_schedule streamKey_spec letters sletters_key remove_insert remove_meas
  boxRows boxRows_meas fill_count fill_mark stamp_congr)
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {n : Counts} {b : Bits}
  {r s t Δ : Time} {y a i : ℤ} {q : ℕ} {x : ClockField} {Λ : Finset ℤ}

/-- A turn with a short wait becomes `waitAt` when its launch is deleted. -/
lemma turn_deleted (hd : MoveDuality) (hg : MoveGain) (hn : regular n) (hy : 1 ≤ y) {p : Split} (h : isTurn Λ y a r t n b p)
    (hs : shortWait y a Δ t n b p) :
    p.2.1.1 ∈ Λ ∧ ∃ k < fieldOf n b (p.2.1.1,true) t,
      r < point (fieldOf n b) (p.2.1.1,true) t k ∧
      waitAt Λ y a Δ t p.2.1.1 (removeAt (p.2.1.1,true)
        (point (fieldOf n b) (p.2.1.1,true) t k) (fieldOf n b))
        (point (fieldOf n b) (p.2.1.1,true) t k) := by
  obtain ⟨he,hi,hc,hnear⟩ := turn_dropped hd hg hy h.2.1.1 h.2.1.2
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
      (contest y (a:ℝ) (letters b p.1)).cut := by rw [cutOf, sletters_key]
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
theorem short_price (hd : MoveDuality) (hg : MoveGain) (h : MarkedClocks α P N B) (hy : 1 ≤ y) (q : ℕ) (a : ℤ) (Δ r t : Time) :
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
      obtain ⟨hi,k,hk,hr,hw⟩ := turn_deleted hd hg hω.1 hy g hs'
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

end TetrominoDeposition.Sh.Lower
