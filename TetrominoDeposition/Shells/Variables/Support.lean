/-
Le Chen. Right continuity and monotonicity under any finite sequence of deterministic splices.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Recolour
public import TetrominoDeposition.Shells.Variables.Exchange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (RecordZ AxisZ Copies Tag Horizon Bits)
open Graphical (Counts Time regular)
open scoped Topology

/-- Pathwise regularity which can be verified before passing to the
coordinate law. Only the values to the right are needed here. -/
def Trace (x : RecordZ) : Prop :=
  ∀ p, x p 0 = 0 ∧ Monotone (x p) ∧ ∀ t, ∀ᶠ s in 𝓝[>] t, x p s = x p t

lemma trace_store {n : Counts} (hn : regular n) (b : Bits) :
    Trace (Cell.storeField (Cell.fieldOf n b)) := by
  intro p
  let f := Cell.stream p.2 n b p.1
  obtain ⟨hz,hm,hc,_⟩ := ((Cell.decomposition _ hn b).2 p.2).1 p.1
  refine ⟨by simp [Cell.storeField,Cell.fieldOf,hz],fun s t h => Int.ofNat_le.mpr (hm h),?_⟩
  intro t
  have hs : ∀ᶠ x in 𝓝 (f t), x = f t := by simp
  filter_upwards [(hc.isRightContinuous t).eventually hs] with s he
  exact congrArg Int.ofNat he

lemma trace_splice {x y : RecordZ} (hx : Trace x) (hy : Trace y) (b : Horizon) :
    Trace (Cell.splice b x y) := by
  intro p
  obtain ⟨xz,xm,xc⟩ := hx p
  obtain ⟨yz,ym,yc⟩ := hy p
  refine ⟨by simp [Cell.splice, yz], ?_, ?_⟩
  · intro s t h
    unfold Cell.splice
    have h1 := ym (min_le_min_right (b p) h)
    rcases le_total s (b p) with hs|hs
    · rw [min_eq_left hs]
      have := xm (min_le_left t (b p))
      rw [min_eq_left hs] at h1
      omega
    · rw [min_eq_right hs, min_eq_right (hs.trans h)]
      have := xm h
      omega
  · intro t
    rcases lt_or_ge t (b p) with ht|ht
    · filter_upwards [Ioo_mem_nhdsGT ht,yc t] with s hs he
      simp only [Cell.splice, min_eq_left hs.2.le, min_eq_left ht.le, he,sub_self]
    · filter_upwards [eventually_mem_nhdsWithin,xc t] with s hs he
      rw [Cell.splice,Cell.splice,min_eq_right (ht.trans (le_of_lt hs)),min_eq_right ht,he]

def Smooth (z : Copies) := ∀ i b : Bool, Trace (side b (side i z))

lemma smooth_exchange {z : Copies} (h : Smooth z) (b : Horizon) :
    Smooth (Cell.exchangeAt b z) := by
  intro i j
  cases i
  · cases j
    · exact trace_splice (h false false) (h true false) b
    · exact trace_splice (h false true) (h true true) b
  · cases j
    · exact trace_splice (h true false) (h false false) b
    · exact trace_splice (h true true) (h false true) b

lemma smooth_assign {z : Copies} (h : Smooth z) (H : ℝ → ℝ) (D : ℝ) (L : List ℕ) :
    Smooth (assign H D L z) := by
  induction L generalizing z with
  | nil => exact h
  | cons l L ih => exact ih (smooth_exchange h _)

end TetrominoDeposition.Shells.Variables
