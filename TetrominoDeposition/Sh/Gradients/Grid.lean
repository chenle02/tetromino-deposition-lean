/-
Le Chen. I12c. A finite set of tests on the clocks controls all the required connections.
Book, Chapter 20. The union estimate adapts Exchange.Weights.gradients to measurable clock
tests.
-/
module

public import TetrominoDeposition.Sh.Gradients.Compare
public import TetrominoDeposition.Exchange.WitnessGradients

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Cuts.Gradient

open Graphical (Counts Time good Clocks)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post Span)
open Witness (Datum)

universe u

variable {n : Counts} {a b c : Layer} {i j x y : ℤ} {d : Data} {S : Scales}
  {p q : History} {H t : Time} {v K R L : ℝ}

open Exchange.Weights (union_bound)

def Test (f : Counts → Prop) (e : ℝ) : Prop :=
  ∃ A : Set Counts, MeasurableSet A ∧
    (∀ n, good n → n ∈ A → f n) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → P.real {ω | N ω ∉ A} ≤ e

lemma combine {f g h : Counts → Prop} {e r : ℝ} (hf : Test.{u} f e) (hg : Test.{u} g r)
    (hi : ∀ n, good n → f n → g n → h n) : Test.{u} h (e+r) := by
  obtain ⟨A,hA,ha,h₁⟩ := hf
  obtain ⟨B,hB,hb,h₂⟩ := hg
  refine ⟨A ∩ B,hA.inter hB,fun n hn h => hi n hn (ha n hn h.1) (hb n hn h.2),?_⟩
  intro Ω _ P _ N hN
  refine le_trans (measureReal_mono (show {ω | N ω ∉ A ∩ B} ⊆
    {ω | N ω ∉ A} ∪ {ω | N ω ∉ B} from fun _ h => not_and_or.mp h)) ?_
  exact (measureReal_union_le _ _).trans (add_le_add (h₁ Ω P N hN) (h₂ Ω P N hN))

lemma grid {r ρ z : ℝ} (hr : Rate.{u} r) {Q w : ℕ} (hw : 1 ≤ w) (hQ : 1 ≤ Q)
    (ht : ρ + z + 3 + r ≤ r*w) :
    Test.{u} (fun n => Links n Q w ρ) (30 * (Q:ℝ)^3 * Real.exp (-z)) := by
  let I := Finset.Icc (-(Q:ℤ)) Q
  let J := Finset.Icc (-(2*Q:ℤ)) (2*Q)
  let B (k : ℕ) (y x : ℤ) := if |(x:ℝ)-y| ≤ ρ+3 then miss (lo k w) (w-1) x y else ∅
  let A := ⋃ k ∈ Finset.range (Q+1), ⋃ y ∈ I, ⋃ x ∈ J, B k y x
  have hm : MeasurableSet A := by
    refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ => ?_
    unfold B
    split
    · exact miss_meas _ _ _ _
    exact MeasurableSet.empty
  refine ⟨Aᶜ,hm.compl,?_,?_⟩
  · intro n _ h k hk y x hy hx hxy he
    obtain ⟨y1,y2⟩ := abs_le.mp hy
    obtain ⟨x1,x2⟩ := abs_le.mp hx
    have hy' : y ∈ I := Finset.mem_Icc.mpr ⟨by exact_mod_cast y1,by exact_mod_cast y2⟩
    have hx' : x ∈ J := Finset.mem_Icc.mpr ⟨by exact_mod_cast x1,by exact_mod_cast x2⟩
    apply h
    simp only [A,mem_iUnion]
    exact ⟨k,Finset.mem_range.mpr (by omega),y,hy',x,hx',by simpa only [B,ite_eq_left hxy]⟩
  intro Ω _ P _ N hN
  let E (k : ℕ) (y x : ℤ) := N ⁻¹' B k y x
  have hb (k : ℕ) (y x : ℤ) : P (E k y x) ≤ ENNReal.ofReal (Real.exp (-z)) := by
    unfold E B
    split
    next h =>
      rw [← ofReal_measureReal]
      apply ENNReal.ofReal_le_ofReal
      refine (hr Ω P N hN (lo k w) (w-1) x y).trans (Real.exp_le_exp.mpr ?_)
      rw [Nat.cast_sub hw,Int.cast_sub]
      push_cast
      linarith
    simp
  have he : {ω | N ω ∉ Aᶜ} = ⋃ k ∈ Finset.range (Q+1), ⋃ y ∈ I, ⋃ x ∈ J, E k y x := by
    ext ω
    simp [A,E]
  have hu := union_bound (P := P) (Finset.range (Q+1))
    (fun k _ => union_bound I (fun y _ => union_bound J (fun x _ => hb k y x)))
  have ci : (I.card:ℝ) = 2*Q+1 := by
    have : (I.card:ℤ) = 2*Q+1 := by
      simp only [I,Int.card_Icc]; rw [Int.toNat_of_nonneg (by omega)]; ring
    exact_mod_cast this
  have cj : (J.card:ℝ) = 4*Q+1 := by
    have : (J.card:ℤ) = 4*Q+1 := by
      simp only [J,Int.card_Icc]; rw [Int.toNat_of_nonneg (by omega)]; ring
    exact_mod_cast this
  rw [he,← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_measureReal (measure_ne_top P _)]
  refine hu.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [ci,cj,Finset.card_range,Nat.cast_add,Nat.cast_one]
  have h : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  calc
    _ ≤ (2*Q:ℝ) * (3*Q * (5*Q * Real.exp (-z))) := by gcongr <;> linarith
    _ = _ := by ring

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
