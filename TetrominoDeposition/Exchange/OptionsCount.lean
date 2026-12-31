/-
Le Chen. The second moment of the count test on the grid, against a weight which
reads only the clocks outside one larger box. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsCountTarget
import TetrominoDeposition.Exchange.OptionsScales

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Variables (Scales)

namespace CountGrid

/-- A bound on every event of g is a bound against g. -/
lemma weight_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {Z g : α → ℝ≥0∞}
    (hg : Measurable g) {K : ℝ≥0∞} (h : ∀ B : Set ℝ≥0∞, MeasurableSet B →
      ∫⁻ x in g ⁻¹' B, Z x ∂μ ≤ K * μ (g ⁻¹' B)) (hZ : Measurable Z) :
    ∫⁻ x, g x * Z x ∂μ ≤ K * ∫⁻ x, g x ∂μ := by
  have hle : (μ.withDensity Z).map g ≤ K • μ.map g := by
    refine Measure.le_iff.mpr fun B hB => ?_
    rw [Measure.map_apply hg hB,withDensity_apply _ (hg hB),smul_apply,
      Measure.map_apply hg hB]
    exact h B hB
  calc ∫⁻ x, g x * Z x ∂μ = ∫⁻ x, g x ∂μ.withDensity Z := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hZ hg]
        simp only [Pi.mul_apply,mul_comm]
    _ = ∫⁻ y, y ∂(μ.withDensity Z).map g := (lintegral_map measurable_id hg).symm
    _ ≤ ∫⁻ y, y ∂(K • μ.map g) := lintegral_mono' hle le_rfl
    _ = K * ∫⁻ x, g x ∂μ := by
        rw [lintegral_smul_measure]
        exact congrArg (K * ·) (lintegral_map measurable_id hg)

/-- Integers whose multiples of s lie in an interval of length at most m s. -/
lemma multiples {s x L : ℝ} (hs : 0 < s) {m : ℕ} (hL : L ≤ m*s) :
    ∃ J : Finset ℤ, J.card ≤ m+1 ∧ ∀ n : ℤ, (n:ℝ)*s ∈ Icc x (x+L) → n ∈ J := by
  refine ⟨Finset.Icc ⌈x/s⌉ (⌈x/s⌉+m),by rw [Int.card_Icc]; omega,
    fun n hn => Finset.mem_Icc.mpr ⟨?_,?_⟩⟩
  · exact Int.ceil_le.mpr ((div_le_iff₀ hs).mpr hn.1)
  · have h1 : (n:ℝ) ≤ x/s + m := by
      rw [← sub_le_iff_le_add,← sub_nonneg]
      have : 0 ≤ (x + m*s - n*s)/s := div_nonneg (by linarith [hn.2]) hs.le
      have e : (x + m*s - n*s)/s = x/s - (n-m) := by field_simp; ring
      rwa [e] at this
    have h2 : (n:ℝ) ≤ ((⌈x/s⌉+m : ℤ) : ℝ) := by
      push_cast
      linarith [Int.le_ceil (x/s)]
    exact_mod_cast h2

lemma packed {S : Scales} {r N : ℝ} (hr : 0 < r) (hW : 0 < S.W r)
    (hW6 : S.W (6*r) ≤ 6*S.W r) (T : Finset (ℤ × ℤ))
    (hT : ∀ a ∈ T, Count.Room N (6*r) (countCentre S r a)) :
    Count.Packed N (6*r) (S.W (6*r)) 343 fun i : T => countCentre S r i := by
  classical
  refine ⟨fun i => ⟨(hT i i.2).low,(hT i i.2).high⟩,fun a b => ?_⟩
  have hc : S.W r ≤ ((⌈S.W r⌉ : ℤ) : ℝ) := Int.le_ceil _
  obtain ⟨J,hJ,h1⟩ := multiples (x := a+3*r) (L := 6*r) (m := 48) (s := r/8) (by positivity)
    (by push_cast; linarith)
  obtain ⟨J',hJ',h2⟩ := multiples (x := b) (L := S.W (6*r)) (m := 6) (hW.trans_le hc)
    (by push_cast; linarith)
  have hsub : ∀ i ∈ Finset.univ.filter (fun i : T => (countCentre S r i).1 ∈ Icc a (a+6*r) ∧
      (countCentre S r i).2 ∈ Icc b (b+S.W (6*r))), (i : ℤ × ℤ) ∈ J ×ˢ J' := by
    intro i hi
    obtain ⟨-,h3,h4⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_product.mpr ⟨h1 _ ?_,h2 _ ?_⟩
    · simp only [countCentre,gridTime,mem_Icc] at h3 ⊢
      constructor <;> linarith [h3.1,h3.2]
    · simpa only [countCentre,gridSite,Int.cast_mul] using h4
  calc _ ≤ (J ×ˢ J').card :=
        Finset.card_le_card_of_injOn _ hsub Subtype.val_injective.injOn
    _ ≤ 49*7 := by
        rw [Finset.card_product]
        exact Nat.mul_le_mul hJ hJ'
    _ = 343 := by norm_num

end CountGrid

open CountGrid in
theorem countSupply.{u} : CountSupply.{u} := by
  intro Ω _ P _ f μ _ S v hS hE C hC
  obtain ⟨G,hG⟩ := hE C hC 2 two_pos (1/10) (by norm_num)
  obtain ⟨K,hK,hev⟩ := hG 343
  have h6 : Tendsto (fun r : ℝ => 6*r) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  refine ⟨fun r => G (6*r),K,hK,?_⟩
  filter_upwards [h6.eventually hev,eventually_ge_atTop S.t₀] with r ⟨htest,hu⟩ hr0
  refine ⟨htest,fun N b hreach => ?_⟩
  have hr : 0 < r := zero_lt_one.trans_le (hS.t₀_ge.trans hr0)
  have hW : 0 < S.W r := pow_pos (hS.pos r hr) 2
  have hW6 : S.W (6*r) ≤ 6*S.W r := by
    have := width_ratio hS hr0 (show r ≤ 6*r by linarith)
    rwa [mul_div_cancel_right₀ _ hr.ne'] at this
  let U := PUnit.{u+1}
  let ν : Measure U := Measure.dirac PUnit.unit
  have hbm : Count.MeasurableRewards fun _ : AxisZ × U => b := fun j =>
    ⟨fun i => ⟨MeasurableSet.const _,measurable_const⟩,
      fun i => ⟨MeasurableSet.const _,measurable_const⟩⟩
  obtain ⟨E,hE1,hE2⟩ := hu U ν N (fun _ => b) hbm
  let e : AxisZ → AxisZ × U := fun X => (X,PUnit.unit)
  have he : Measurable e := measurable_id.prodMk measurable_const
  have hmap : μ.map e = μ.prod ν := (Measure.prod_dirac PUnit.unit).symm
  refine ⟨fun z => e ⁻¹' E z,fun z => ⟨he (hE1 z).1,fun X hX => (hE1 z).2 (e X) hX⟩,?_⟩
  intro T lo hi F g hroom hbox hg hgo
  let z : T → Count.Centre := fun i => countCentre S r i
  have hreach' : ∀ᵐ w ∂P.prod ν, Count.Reached N (f w.1) b :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae hreach
  have hread : Count.Exterior (6*r) (S.W (6*r)) z fun _ : AxisZ × U => b :=
    fun _ _ _ _ _ _ => rfl
  have hm := (hE2 T z (packed hr hW hW6 T hroom) hread hreach').1
  let Z : AxisZ → ℝ≥0∞ := fun X => (∑ a ∈ T, (e ⁻¹' E (countCentre S r a) ∩
    G (6*r) (countCentre S r a)).indicator (fun _ => (1:ℝ≥0∞)) X) ^ 2
  have hZm : Measurable Z := (Finset.measurable_sum _ fun a _ => measurable_const.indicator
    ((he (hE1 _).1).inter (htest _).1)).pow_const 2
  have hZ : ∀ X, Z X = Count.tally (G (6*r)) E z (e X) ^ 2 := fun X =>
    congrArg (· ^ 2) (Finset.sum_coe_sort T fun a => (e ⁻¹' E (countCentre S r a) ∩
      G (6*r) (countCentre S r a)).indicator (fun _ => (1:ℝ≥0∞)) X).symm
  have htm : Measurable fun w => Count.tally (G (6*r)) E z w ^ 2 :=
    (Finset.measurable_sum _ fun i _ => measurable_const.indicator
      ((hE1 _).1.inter (measurable_fst (htest _).1))).pow_const 2
  refine weight_le (Z := Z) hg (fun B hB => ?_) hZm
  let H : Set (AxisZ × U) := Prod.fst ⁻¹' (g ⁻¹' B)
  have hH : MeasurableSet H := measurable_fst (hg hB)
  have hext : Count.Exterior (6*r) (S.W (6*r)) z fun w => w ∈ H := by
    intro X X' hX hX' ho y
    have : g X = g X' := hgo X X' hX hX' fun t m hn =>
      ho t m fun i hi' => hn (hbox i i.2 t m.1 hi')
    change (g X ∈ B) = (g X' ∈ B)
    rw [this]
  have h := hm H hH hext
  rw [← hmap,Measure.restrict_map he hH,lintegral_map htm he,Measure.map_apply he hH] at h
  simp only [hZ]
  exact h

end TetrominoDeposition.Exchange
