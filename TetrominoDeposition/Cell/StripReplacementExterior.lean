/-
Le Chen. Equality of launches inside the retained moving interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripReplacementPair
public import TetrominoDeposition.Cell.StripAgreementPair

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripReplacement

open StripAgreement

def outside (T a l : Time) (ν : ℝ) (W K : ℕ) (z : ℤ) : Set Time :=
  {t | t ∈ Ioc a (a+l) ∧ relativeSite T ν t z ∉
    Ico (-(K:ℝ)*W) (((K:ℝ)+1)*W)}

variable {T a l t : Time} {ν : ℝ} {W K : ℕ} {z : ℤ} {v : SlideList}

lemma inside (ht : t ∈ Ioc a (a+l)) (ho : t ∉ outside T a l ν W K z) :
    z + ⌊-ν * ((T:ℝ) - a) + ν*((t-a : Time) : ℝ)⌋ ∈ retainedRows W K := by
  have h : relativeSite T ν t z ∈ Ico (-(K:ℝ)*W) (((K:ℝ)+1)*W) :=
    Classical.byContradiction fun hn => ho ⟨ht,hn⟩
  rw [show relativeSite T ν t z = (z:ℝ) +
      (-ν * ((T:ℝ) - a) + ν*((t-a : Time) : ℝ)) by
    rw [relativeSite, NNReal.coe_sub ht.1.le]
    ring] at h
  rw [retainedRows, mem_Ico, ← Int.floor_intCast_add, Int.le_floor, Int.floor_lt]
  exact_mod_cast h

def record (f : Film) := (frames f,flags f)

lemma record_fire (f : Film) (z : ℤ) (t : Time) (e : Mark) :
    fires (record f).1 (marks (record f).2) z t e ↔ fired f z t e := by
  rw [fired, tape_eq]
  rfl

lemma exterior (f : Film) (p : Film × Film) :
    let A := retainedRows W K
    let X := refreshChild a l v f
    let ok := fun g => regular (frames (X g)) ∧ aligned l v (-ν*((T:ℝ)-a)) ν g
    ok p.1 → ok (spliceRows A p) →
    sameExterior T (outside T a l ν W K) (record (X p.1)) (record (X (spliceRows A p))) := by
  intro A X ok h₁ h₂ z t ht ho e
  rw [record_fire, record_fire]
  by_cases h : t ∈ Ioc a (a+l)
  · unfold X
    rw [in_child h₁.1 h₁.2 h, in_child h₂.1 h₂.2 h]
    exact (retained (inside h ho) p (t-a) e).symm
  exact off_child h₁.1 h₂.1 ht.1 h z e

end StripReplacement

end TetrominoDeposition.Cell
