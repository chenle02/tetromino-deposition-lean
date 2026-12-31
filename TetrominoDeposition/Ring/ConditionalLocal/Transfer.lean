/-
Le Chen. One test for the line, the ring and both copies of each launch. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLocal.Reader
public import TetrominoDeposition.Ring.ConditionalLocal.Line
public import TetrominoDeposition.Ring.ConditionalLocal.Word
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Confined Box Lift

variable {s t : Time} {x : ℤ} {v E : ℝ}

lemma line_reader (hst : s ≤ t) {J : Set ℤ} (hx : x ∈ J) (hv : 0 ≤ v) (he : 0 ≤ E)
    (n : Counts) (m : Cell.Bits) (hn : regular n) :
    localData J s t id n m ∈ reader s t x J v E ↔ line s t x J v E n m :=
  (read_line hst x J v E n m hn).trans (Returns.line_iff hn m hst hx hv he).symm

lemma word_reader {p q : ℤ} (hst : s ≤ t) (hx : x ∈ Icc p q) (hv : 0 ≤ v) (he : 0 ≤ E)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (hinj : InjOn (fun y : ℤ => (y : ZMod L)) (Icc p q))
    (n : Counts) (m : Cell.Bits) (hn : regular n) :
    let J := Icc p q
    let w := word L n m
    let ok := localData J s t (rep L) n m ∈ reader s t x J v E
    (ok ↔ onWord s t x J v E w) ∧ (ok ↔ onWord s t x J v E (doubled ∘ w)) := by
  intro J w ok
  have hp := prefix_word L hn m
  constructor
  · refine Iff.trans ?_ (word_iff hp hst hx hv he).symm
    exact read_iff hst fun a b hs hab ht =>
      (read_pair hL hinj hs hab ht n m hn x (v*((b:ℝ)-a)-E)).1
  · refine Iff.trans ?_ (word_iff (w:=doubled ∘ w) (prefix_double hp) hst hx hv he).symm
    apply read_iff hst
    intro a b hs hab ht
    dsimp only [comp_apply,w]
    rw [drop_double (hp a b hab)]
    exact (read_pair hL hinj hs hab ht n m hn x (v*((b:ℝ)-a)-E)).2

lemma band (x : ℤ) (b : ℝ) :
    {y : ℤ | |(y : ℝ) - x| ≤ b^2} = Icc ⌈(x:ℝ)-b^2⌉ ⌊(x:ℝ)+b^2⌋ := by
  ext y
  rw [mem_ofPred_eq,mem_Icc,Int.ceil_le,Int.le_floor,abs_le]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

lemma transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} (hm : MarkedClocks α P N M)
    (hst : s ≤ t) (x : ℤ) (b : ℝ) (hv : 0 ≤ v) (he : 0 ≤ E)
    (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (hi : InjOn (fun y : ℤ => (y : ZMod L)) {y : ℤ | |(y : ℝ)-x| ≤ b^2}) :
    let J := {y : ℤ | |(y : ℝ)-x| ≤ b^2}
    let X := fun ω => localData J s t id (N ω) (M ω)
    let Y := fun ω => localData J s t (rep L) (N ω) (M ω)
    let H := reader s t x J v E
    (∀ n m, regular n →
      let w := word L n m
      let ok := localData J s t (rep L) n m ∈ H
      (ok ↔ onWord s t x J v E w) ∧ (ok ↔ onWord s t x J v E (doubled ∘ w))) ∧
    Measurable Y ∧ P.real (Y ⁻¹' Hᶜ) = P.real (X ⁻¹' Hᶜ) := by
  have hx : x ∈ {y : ℤ | |(y : ℝ)-x| ≤ b^2} := by simp [sq_nonneg]
  rw [band] at hx hi ⊢
  intro J X Y H
  obtain ⟨_,hy,hxy⟩ := localData_law hi s t hm hm
  exact ⟨word_reader hst hx hv he hL hi,hy,
    congrArg ENNReal.toReal (hxy.measure_mem_eq (reader_meas s t x J v E).compl).symm⟩

end TetrominoDeposition.Ring.Returns
