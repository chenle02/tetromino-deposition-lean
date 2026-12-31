/- Le Chen. A4. Count centres that pass their geometry test and the same local test in each finite family. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Density
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Addition (clip)
open Shells.Variables (radius)
open scoped ENNReal NNReal
open ProbabilityTheory

variable {n m : Counts} {T : Time} {d : Data} {z w : Point} {v K D W b h L r ξ : ℝ}
  {S : Scales} {F : Finset Point} {p : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

variable {G G' : Point → Set Counts}

def marked (S : Scales) (d : Data) (v K r : ℝ) (G : Point → Set Counts) (z : Point) :=
  passes S d v K r z ∩ (clip d.T z r (S.W r)) ⁻¹' G z

lemma marked_meas (S : Scales) (d : Data) (v K r : ℝ)
    (hg : ∀ z, MeasurableSet (G z)) (z : Point) :
    MeasurableSet (marked S d v K r G z) :=
  (passes_meas _ _ _ _ _ _).inter ((hg z).preimage (clip_meas _ _ _ _))

def finalSet (S : Scales) (d : Data) (K r : ℝ) :=
  outcome d r (S.W r) K (8*(K*S.B r))

lemma finalSet_meas (S : Scales) (d : Data) (K r : ℝ) (z : Point) :
    MeasurableSet (finalSet S d K r z) := outcome_meas _ _ _ _ _ _

lemma final_mass (hn : good n) (hr : 0 < r) (hw : 0 < S.W r)
    (hi₀ : ∀ z ∈ F, Inside d r z) (hf : Spaced S r F) :
    mass F (finalSet S d K r) n ≤ capacity K := by
  rw [mass_eq,Nat.cast_le]
  exact multiplicity hr hw hf (Finset.filter_subset _ _) fun z hz =>
    (outcome_iff hn hr (hi₀ z (Finset.mem_filter.mp hz).1)).mp (Finset.mem_filter.mp hz).2

lemma survive {E U : Point → Set Counts}
    (hr : 0 < r) (hw : 0 < S.W r) (hk : 10 ≤ K) (hf : Spaced S r F)
    (hs : ∀ w ∈ F, n ∈ E w → ¬Overlap r (S.W r) z w → m ∈ U w) :
    mass F E n ≤ mass F U m + capacity K := by
  let I := F.filter fun w => Overlap r (S.W r) z w
  let J := F.filter fun w => m ∈ U w
  have hi₀ : I.card ≤ capacity K :=
    packed hr hw hf (Finset.filter_subset _ _) fun w h =>
      overlap_near hr hw hk (Finset.mem_filter.mp h).2
  have hsub : (F.filter fun w => n ∈ E w) ⊆ J ∪ I := by
    intro w h
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    by_cases hh : Overlap r (S.W r) z w
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h₁,hh⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h₁,hs w h₁ h₂ hh⟩)
  rw [mass_eq,mass_eq,← Nat.cast_add,Nat.cast_le]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le J I).trans
    (Nat.add_le_add_left hi₀ _))

lemma changed (C : Change S d n m v K r b h L z) (hD : 1 ≤ D) (hl : L ≤ D*S.B r)
    (hB : 0 < S.B r) (hf : Spaced S r F) (hi₀ : ∀ z ∈ F, Inside d r z)
    (hg : ∀ w, G w ⊆ G' w) (hc : n ∈ marked S d v K r G z) :
    m ∈ finalSet S d K r z ∧ mass F (marked S d v K r G) n ≤
      mass F (marked S d v (D+6*K) r G') m + capacity K := by
  have hw : 0 < S.W r := by linarith only [C.hw]
  have hK : K ≤ D+6*K := by linarith only [hD,C.hk]
  obtain ⟨ho,hv⟩ := C.success ((passes_iff C.old C.hr C.hz).mp hc.1)
  have h₁ (A : Sources) (ha : A ∈ ({d.A,d.right} : Set Sources)) :
      value m d v A + 2*(K*S.B r) ≤ value n d v A + (D+6*K)*S.B r := by
    linarith only [hv A ha,hl]
  refine ⟨(outcome_iff C.new C.hr C.hz).mpr ho,survive (z := z) C.hr hw C.hk hf ?_⟩
  rintro w h₀ ⟨h₃,h₄⟩ hx
  have hh := keep_other C.old.1 C.new C.add.1 C.hr (mul_le_mul_of_nonneg_right hK hw.le)
    (mul_le_mul_of_nonneg_right hK hB.le) (h₁ d.A (by simp)) (h₁ d.right (by simp))
    ((passes_iff C.old C.hr (hi₀ w h₀)).mp h₃)
  refine ⟨(passes_iff C.new C.hr (hi₀ w h₀)).mpr hh,?_⟩
  rw [mem_preimage,clip_same C.old.1 C.new.1 C.add C.hr C.hb (hi₀ w h₀) hw.le hx]
  exact hg w h₄

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
