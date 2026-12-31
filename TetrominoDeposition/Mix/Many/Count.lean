/-
Le Chen. Proof of L:mix-many, second part: the count of the centres of
one radius, with a bound common to all fractions. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Many.Fail
public import TetrominoDeposition.Mix.MeetingCountTarget
public import TetrominoDeposition.Exchange.OptionsModelCountTarget
import TetrominoDeposition.Exchange.OptionsCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.Many

open Ages (Diagram)
open Cell (AxisZ)
open Exchange
open Shells

universe v

/-- The site of the mesh point a, for the unit of space w. -/
def meshPlace (w : ℝ) (a : ℤ × ℤ) : ℤ := a.2 * ⌈w⌉

/-- The centre of the count at the mesh point a, for the physical radius s: 3s before it. -/
def countAt (s w : ℝ) (a : ℤ × ℤ) : Count.Centre := (gridTime s a - 3*s,(meshPlace w a : ℝ))

lemma film_prob {S : Type*} [MeasurableSpace S] (X : Diagram S) :
    IsProbabilityMeasure (filmLaw X) := by
  have := X.prob
  have := Cell.stored_prob X.clocks
  rw [film_prod X]
  infer_instance

/-- The mesh centres of one radius have bounded multiplicity. -/
lemma mesh_packed {s w w₆ N : ℝ} (hs : 0 < s) (hw : 0 < w) (hw6 : w₆ ≤ 6*w)
    (T : Finset (ℤ × ℤ)) (hT : ∀ a ∈ T, Count.Room N (6*s) (countAt s w a)) :
    Count.Packed N (6*s) w₆ 343 fun i : T => countAt s w i := by
  classical
  refine ⟨fun i => ⟨(hT i i.2).low,(hT i i.2).high⟩,fun a b => ?_⟩
  have hc : w ≤ ((⌈w⌉ : ℤ) : ℝ) := Int.le_ceil _
  obtain ⟨J,hJ,h1⟩ := CountGrid.multiples (x := a+3*s) (L := 6*s) (m := 48) (s := s/8)
    (by positivity) (by push_cast; linarith)
  obtain ⟨J',hJ',h2⟩ := CountGrid.multiples (x := b) (L := w₆) (m := 6) (hw.trans_le hc)
    (by push_cast; linarith)
  have hsub : ∀ i ∈ Finset.univ.filter (fun i : T => (countAt s w i).1 ∈ Icc a (a+6*s) ∧
      (countAt s w i).2 ∈ Icc b (b+w₆)), (i : ℤ × ℤ) ∈ J ×ˢ J' := by
    intro i hi
    obtain ⟨-,h3,h4⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_product.mpr ⟨h1 _ ?_,h2 _ ?_⟩
    · simp only [countAt,gridTime,mem_Icc] at h3 ⊢
      constructor <;> linarith [h3.1,h3.2]
    · simpa only [countAt,meshPlace,Int.cast_mul] using h4
  calc _ ≤ (J ×ˢ J').card :=
        Finset.card_le_card_of_injOn _ hsub Subtype.val_injective.injOn
    _ ≤ 49*7 := by
        rw [Finset.card_product]
        exact Nat.mul_le_mul hJ hJ'
    _ = 343 := by norm_num

/-- **The count at one radius**, uniform: `Exchange.CountSupply` for all diagrams at once. Here A is
the scale at r and A₆ the scale at 6r. -/
theorem uniform_count (hcount : UniformMeetingCount.{v}) {C : ℝ} (hC : 10 ≤ C) :
    ∃ (G : ∀ (S : Type v) [MeasurableSpace S], Diagram S → ℝ → Count.Centre → Set AxisZ)
      (K : ℝ≥0∞) (r₀ : ℝ), K < ∞ ∧ 1 ≤ r₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (r A A₆ : ℝ), r₀ ≤ r → 0 < A →
        IsScale X (6*r) A₆ → A₆^2 ≤ 6*A^2 →
        Count.Tests (filmLaw X) (6*(r/X.α)) (A₆^2) (1/10) (G S X r) ∧
        ∀ (N : ℝ) (b : Count.Rewards), (∀ᵐ w ∂X.law.prod X.law, Count.Reached N (film X w) b) →
          ∃ E : Count.Centre → Set AxisZ,
            (∀ z, MeasurableSet (E z) ∧ ∀ Y, RegularAxis Y →
              (Y ∈ E z ↔ Count.Evidence (rawSpeed X) N (6*(r/X.α)) (A₆/X.d) (A₆^2) C z Y b)) ∧
            ∀ (T : Finset (ℤ × ℤ)) (lo hi : ℝ) (F : Set ℤ) (g : AxisZ → ℝ≥0∞),
              (∀ a ∈ T, Count.Room N (6*(r/X.α)) (countAt (r/X.α) (A^2) a)) →
              (∀ a ∈ T, ∀ t i, Count.InBox (6*(r/X.α)) (A₆^2) (countAt (r/X.α) (A^2) a) t i →
                t ∈ Icc lo hi ∧ i ∈ F) →
              Measurable g → OffBox lo hi F g →
              ∫⁻ Y, g Y * (∑ a ∈ T, (E (countAt (r/X.α) (A^2) a) ∩
                G S X r (countAt (r/X.α) (A^2) a)).indicator (fun _ => (1:ℝ≥0∞)) Y) ^ 2
                  ∂filmLaw X ≤ K * ∫⁻ Y, g Y ∂filmLaw X := by
  obtain ⟨G,hG⟩ := hcount C hC 2 two_pos (1/10) (by norm_num)
  obtain ⟨K,r₀,hK,hr₀,hev⟩ := hG 343
  refine ⟨fun S _ X r => G S X (6*r),K,r₀,hK,hr₀,fun S _ X r A A₆ hr hA0 hA₆ hW6 => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le (hr₀.trans hr)
  obtain ⟨htest,hu⟩ := hev S X (6*r) A₆ (by linarith) hA₆
  rw [show 6*r/(X.α:ℝ) = 6*(r/X.α) from mul_div_assoc _ _ _] at htest hu
  refine ⟨htest,fun N b hreach => ?_⟩
  have := X.prob
  have hs : 0 < r/X.α := div_pos hr0 X.pos
  have hW : 0 < A^2 := by positivity
  have := film_prob X
  let U := PUnit.{v+1}
  let ν : Measure U := Measure.dirac PUnit.unit
  have hbm : Count.MeasurableRewards fun _ : AxisZ × U => b := fun j =>
    ⟨fun i => ⟨MeasurableSet.const _,measurable_const⟩,
      fun i => ⟨MeasurableSet.const _,measurable_const⟩⟩
  obtain ⟨E,hE1,hE2⟩ := hu U ν N (fun _ => b) hbm
  let e : AxisZ → AxisZ × U := fun Y => (Y,PUnit.unit)
  have he : Measurable e := measurable_id.prodMk measurable_const
  have hmap : (filmLaw X).map e = (filmLaw X).prod ν := (Measure.prod_dirac PUnit.unit).symm
  refine ⟨fun z => e ⁻¹' E z,fun z => ⟨he (hE1 z).1,fun Y hY => (hE1 z).2 (e Y) hY⟩,?_⟩
  intro T lo hi F g hroom hbox hg hgo
  let z : T → Count.Centre := fun i => countAt (r/X.α) (A^2) i
  have hreach' : ∀ᵐ w ∂(X.law.prod X.law).prod ν, Count.Reached N (film X w.1) b :=
    (Measure.quasiMeasurePreserving_fst (μ := X.law.prod X.law) (ν := ν)).ae hreach
  have hread : Count.Exterior (6*(r/X.α)) (A₆^2) z fun _ : AxisZ × U => b :=
    fun _ _ _ _ _ _ => rfl
  have hm := (hE2 T z (mesh_packed hs hW hW6 T hroom) hread hreach').1
  let Z : AxisZ → ℝ≥0∞ := fun Y => (∑ a ∈ T, (e ⁻¹' E (countAt (r/X.α) (A^2) a) ∩
    G S X (6*r) (countAt (r/X.α) (A^2) a)).indicator (fun _ => (1:ℝ≥0∞)) Y) ^ 2
  have hZm : Measurable Z := (Finset.measurable_sum _ fun a _ => measurable_const.indicator
    ((he (hE1 _).1).inter (htest _).1)).pow_const 2
  have hZ : ∀ Y, Z Y = Count.tally (G S X (6*r)) E z (e Y) ^ 2 := fun Y =>
    congrArg (· ^ 2) (Finset.sum_coe_sort T fun a => (e ⁻¹' E (countAt (r/X.α) (A^2) a) ∩
      G S X (6*r) (countAt (r/X.α) (A^2) a)).indicator (fun _ => (1:ℝ≥0∞)) Y).symm
  have htm : Measurable fun w => Count.tally (G S X (6*r)) E z w ^ 2 :=
    (Finset.measurable_sum _ fun i _ => measurable_const.indicator
      ((hE1 _).1.inter (measurable_fst (htest _).1))).pow_const 2
  refine CountGrid.weight_le (Z := Z) hg (fun B hB => ?_) hZm
  let H : Set (AxisZ × U) := Prod.fst ⁻¹' (g ⁻¹' B)
  have hH : MeasurableSet H := measurable_fst (hg hB)
  have hext : Count.Exterior (6*(r/X.α)) (A₆^2) z fun w => w ∈ H := by
    intro Y Y' hY hY' ho y
    have : g Y = g Y' := hgo Y Y' hY hY' fun t m hn =>
      ho t m fun i hi' => hn (hbox i i.2 t m.1 hi')
    change (g Y ∈ B) = (g Y' ∈ B)
    rw [this]
  have h := hm H hH hext
  rw [← hmap,Measure.restrict_map he hH,lintegral_map htm he,Measure.map_apply he hH] at h
  simp only [hZ]
  exact h

end TetrominoDeposition.Mix.Many
