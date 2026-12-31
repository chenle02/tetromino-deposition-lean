/-
Le Chen. The closed affine strip and its vertical segment test. Book, Chapter 16
(E:tt-strip, E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Interface
public import TetrominoDeposition.Cell.AvoidIndexMeas

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical Chord

namespace Reader

variable {s t T : Time} {z b ζ : ℝ} {i : ℤ}

lemma excluded_closed (T : Time) (z b ζ : ℝ) (i : ℤ) :
    IsClosed (excluded T z b ζ i)ᶜ := by
  simp only [excluded,compl_ofPred,not_lt,modBackAge]
  exact isClosed_le (by fun_prop) continuous_const

/-- Approach a cut from below. The allowed set contains its left limits. -/
lemma keep_limit (h : s < t) (hs : ∀ r ∈ Ico s t, r ∉ excluded T z b ζ i) :
    t ∉ excluded T z b ζ i := by
  have hh : closure (Ico s t) ⊆ (excluded T z b ζ i)ᶜ :=
    closure_minimal (fun r hr => hs r hr) (excluded_closed _ _ _ _ _)
  rw [closure_Ico h.ne] at hh
  exact hh (right_mem_Icc.mpr h.le)

lemma drift_mono (T : Time) (z b : ℝ) (i : ℤ) :
    Monotone (fun r => (i:ℝ) - z - modBackAge 0 T r * b ^ 2 / (T:ℝ)) := by
  intro s t h
  exact sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (show (s:ℝ) ≤ (t:ℝ) from h) _) (sq_nonneg _)) T.coe_nonneg) _

/-- The forbidden times at a site may have two components. Split the
test into its two ordered half spaces before using the span reader. -/
lemma span_meas {Ω : Type*} [MeasurableSpace Ω] {p q : Ω → Time}
    (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | clearSpan (excluded T z b ζ) i (p x) (q x)} := by
  let f := fun r => (i:ℝ) - z - modBackAge 0 T r * b ^ 2 / (T:ℝ)
  let L := fun _ : ℤ => {r | f r < -(4 * ζ * b ^ 2)}
  let R := fun _ : ℤ => {r | 4 * ζ * b ^ 2 < f r}
  have hm : Monotone f := drift_mono _ _ _ _
  have hl : OrdConnected (L i) :=
    ⟨fun _ _ _ hb _ hr => (hm hr.2).trans_lt hb⟩
  have hr : OrdConnected (R i) :=
    ⟨fun _ ha _ _ _ hr => lt_of_lt_of_le ha (hm hr.1)⟩
  have he (s t : Time) : clearSpan (excluded T z b ζ) i s t ↔
      clearSpan L i s t ∧ clearSpan R i s t := by
    simp only [clearSpan,excluded,L,R,f,mem_ofPred_eq,not_lt,abs_le,forall_and]
  simp only [he,ofPred_and]
  exact (clear_test hl hp hq).inter (clear_test hr hp hq)

end Reader

end TetrominoDeposition.Cell.PhysicalConfinement
