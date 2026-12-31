/-
Le Chen. The central score on a long interval and at its endpoints. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RiseTail
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω)
  {η u r l H : ℝ} {N : ℕ} {i j : ℤ}

/-- One event over all the sites, with no independence between test intervals. -/
lemma rise_interval (h : LineInput.{v}) (ht : X.TestAt η u r l H)
    (hl : 0 < l) (hH : 0 < H) (hN : 0 < N) (a : ℝ)
    (hw : (j:ℝ) - i ≤ N*(H/l)) :
    X.law.real {ω | ∃ y ∈ Icc i j,
      r * X.speed u + N*H/2 < X.score a r u y ω} ≤ 4*((N:ℝ)+1)/(N:ℝ)^2 := by
  let E (k : ℕ) := {ω | ∃ z : ℤ, |(z:ℝ)| ≤ H/l ∧
    r * X.speed u + N*H/2 < X.score a r u (z + (i + ⌈(k:ℝ)*(H/l)⌉)) ω}
  have hb (k : ℕ) : X.law.real (E k) ≤ 4/(N:ℝ)^2 :=
    X.rise_tail h ht hH (Nat.cast_pos.mpr hN) a (i + ⌈(k:ℝ)*(H/l)⌉)
  refine (measureReal_mono ?_ (measure_ne_top X.law _)).trans
    ((measureReal_biUnion_finset_le (Finset.range (N+1)) E).trans ?_)
  · rintro ω ⟨y,hy,he⟩
    obtain ⟨k,hk,z,hz,rfl⟩ := rise_cover (div_pos hH hl) hw hy
    exact mem_iUnion₂.mpr ⟨k,hk,z,hz,he⟩
  · refine (Finset.sum_le_sum (fun k _ => hb k)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

lemma shortfall_endpoint (h : LineInput.{v}) (ht : X.TestAt η u r l H)
    (hr : 0 ≤ r) (hH : 0 < H) (hN : 0 < N) (a : ℝ) (y : ℤ) :
    X.law.real {ω | X.score a r u y ω < r * X.speed u - N*H/2} ≤ 2/(N:ℝ) :=
  X.shortfall_tail h ht hH (Nat.cast_pos.mpr hN) (right_mem_Icc.mpr hr) a y

end TetrominoDeposition.Ages.Diagram
