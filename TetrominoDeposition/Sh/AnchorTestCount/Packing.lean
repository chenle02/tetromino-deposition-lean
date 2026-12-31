/- Le Chen. Square A4. Packing the finer refill mesh. Also uses Grid and Multiplicity. Adapted
from Sh/CutMass/Packed/Marked.lean. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Closure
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

open Shells.Diameter (grid grid_mem)

variable {S : Scales} {r W K : ℝ} {a z : Point} {F J : Finset Point}

private lemma floor_range {x B : ℝ} (hW : 0 < W) (hx : |x| ≤ B*W) :
    ⌊x/W⌋ ∈ grid (B+1) := by
  rw [grid_mem,abs_le]
  have h₁ : -(B*W) ≤ x := (abs_le.mp hx).1
  rw [← neg_mul] at h₁
  have hl := (le_div_iff₀ hW).mpr h₁
  have hu := (div_le_iff₀ hW).mpr (abs_le.mp hx).2
  constructor <;> linarith only [Int.floor_le (x/W),Int.lt_floor_add_one (x/W),hl,hu]

private lemma same_cell {x y b : ℝ} (hW : 0 < W) (he : ⌊(x-b)/W⌋ = ⌊(y-b)/W⌋) :
    |x-y| < W := by
  have hy := Int.floor_le ((y-b)/W)
  have hy' := Int.lt_floor_add_one ((y-b)/W)
  rw [← he] at hy hy'
  have xl := (le_div_iff₀ hW).mp (Int.floor_le ((x-b)/W))
  have xu := (div_lt_iff₀ hW).mp (Int.lt_floor_add_one ((x-b)/W))
  have yl := (le_div_iff₀ hW).mp hy
  have yu := (div_lt_iff₀ hW).mp hy'
  rw [abs_lt]
  constructor <;> linarith only [xl,xu,yl,yu]

def Loose (S : Scales) (r : ℝ) (F : Finset Point) : Prop :=
  (F : Set Point).Pairwise fun z w =>
    r/48 ≤ |z.1 - w.1| ∨ S.W r/6 ≤ |(z.2 : ℝ) - w.2|

def meshCapacity (K : ℝ) : ℕ := (grid (144+1)).card * (grid (6*(K+4)+1)).card

lemma meshPacked (hr : 0 < r) (hW : 0 < S.W r) (hF : Loose S r F)
    (hJ : J ⊆ F) (h : ∀ z ∈ J, Nearby r (S.W r) K a z) :
    J.card ≤ meshCapacity K := by
  let f := fun z : Point => (⌊(z.1-a.1)/(r/48)⌋,⌊((z.2 : ℝ)-a.2)/(S.W r/6)⌋)
  rw [meshCapacity,← Finset.card_product]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro z hz
    refine Finset.mem_product.mpr ⟨floor_range (W := r/48) (by positivity) ?_,
      floor_range (W := S.W r/6) (by positivity) ?_⟩
    · linarith only [(h z hz).1]
    · linarith only [(h z hz).2]
  · intro x hx y hy he
    by_contra hxy
    rcases hF (hJ hx) (hJ hy) hxy with ht|hs
    · exact ht.not_gt (same_cell (b := a.1) (W := r/48) (by positivity) (congrArg Prod.fst he))
    · exact hs.not_gt (same_cell (b := (a.2 : ℝ)) (W := S.W r/6) (by positivity) (congrArg Prod.snd he))

variable {d : Data} {n : Counts} {H : ℝ}

lemma meshMultiplicity (hr : 0 < r) (hW : 0 < S.W r) (hF : Loose S r F)
    (hJ : J ⊆ F) (h : ∀ z ∈ J, After d n r (S.W r) K H z) :
    J.card ≤ meshCapacity K := by
  rcases J.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · exact Nat.zero_le _
  exact meshPacked (a := a) hr hW hF hJ fun z hz => close hr (h a ha) (h z hz)

variable {n m : Counts} {T : Time} {d : Data} {z w : Point} {v K D W b h L r ξ : ℝ}
  {S : Scales} {F : Finset Point} {p : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

variable {G G' : Point → Set Counts}

lemma meshFinal (hn : good n) (hr : 0 < r) (hw : 0 < S.W r)
    (hi₀ : ∀ z ∈ F, Inside d r z) (hf : Loose S r F) :
    mass F (finalSet S d K r) n ≤ meshCapacity K := by
  rw [mass_eq,Nat.cast_le]
  exact meshMultiplicity hr hw hf (Finset.filter_subset _ _) fun z hz =>
    (outcome_iff hn hr (hi₀ z (Finset.mem_filter.mp hz).1)).mp (Finset.mem_filter.mp hz).2

lemma meshSurvive {E U : Point → Set Counts}
    (hr : 0 < r) (hw : 0 < S.W r) (hk : 10 ≤ K) (hf : Loose S r F)
    (hs : ∀ w ∈ F, n ∈ E w → ¬Overlap r (S.W r) z w → m ∈ U w) :
    mass F E n ≤ mass F U m + meshCapacity K := by
  let I := F.filter fun w => Overlap r (S.W r) z w
  let J := F.filter fun w => m ∈ U w
  have hi₀ : I.card ≤ meshCapacity K :=
    meshPacked hr hw hf (Finset.filter_subset _ _) fun w h =>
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

lemma meshChanged (C : Change S d n m v K r b h L z) (hD : 1 ≤ D) (hl : L ≤ D*S.B r)
    (hB : 0 < S.B r) (hf : Loose S r F) (hi₀ : ∀ z ∈ F, Inside d r z)
    (hg : ∀ w, G w ⊆ G' w) (hc : n ∈ marked S d v K r G z) :
    m ∈ finalSet S d K r z ∧ mass F (marked S d v K r G) n ≤
      mass F (marked S d v (D+6*K) r G') m + meshCapacity K := by
  have hw : 0 < S.W r := by linarith only [C.hw]
  have hK : K ≤ D+6*K := by linarith only [hD,C.hk]
  obtain ⟨ho,hv⟩ := C.success ((passes_iff C.old C.hr C.hz).mp hc.1)
  have h₁ (A : Sources) (ha : A ∈ ({d.A,d.right} : Set Sources)) :
      value m d v A + 2*(K*S.B r) ≤ value n d v A + (D+6*K)*S.B r := by
    linarith only [hv A ha,hl]
  refine ⟨(outcome_iff C.new C.hr C.hz).mpr ho,meshSurvive (z := z) C.hr hw C.hk hf ?_⟩
  rintro w h₀ ⟨h₃,h₄⟩ hx
  have hh := keep_other C.old.1 C.new C.add.1 C.hr (mul_le_mul_of_nonneg_right hK hw.le)
    (mul_le_mul_of_nonneg_right hK hB.le) (h₁ d.A (by simp)) (h₁ d.right (by simp))
    ((passes_iff C.old C.hr (hi₀ w h₀)).mp h₃)
  refine ⟨(passes_iff C.new C.hr (hi₀ w h₀)).mpr hh,?_⟩
  rw [mem_preimage,clip_same C.old.1 C.new.1 C.add C.hr C.hb (hi₀ w h₀) hw.le hx]
  exact hg w h₄

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
