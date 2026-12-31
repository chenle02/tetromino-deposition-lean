/-
Le Chen. Retaining the displacement penalty across equal full pieces. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FullChain
public import TetrominoDeposition.Ages.SpreadLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {a u r l ξ B V : ℝ}

/-- Translate the entire event to the initial slab and test both signs of the tilt. -/
lemma full_stretch (h : LineInput.{v}) (hk : X.KernelInput) (ht : X.FullTail u r l ξ B V)
    (hr : 0 ≤ r) (hl : 0 < l) (hB : 0 < B) (k : ℕ) (ha : 0 ≤ a) (z : ℝ) (F : Finset ℤ)
    (hF : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ B/l) :
    X.law.real {ω | ∃ y ∈ F, ∃ x q, X.HasScore a (k*r) u x y ω q ∧
      z*B < q - k*r*V + l/4 * |(x:ℝ)-y-ξ*(k*r)|} ≤ 2*chainCost^k * Real.exp (-z/2) := by
  have hp : |u+l/4-u| ≤ l/4 := by
    rw [abs_le]
    constructor <;> linarith only [hl]
  have hm : |u-l/4-u| ≤ l/4 := by
    rw [abs_le]
    constructor <;> linarith only [hl]
  have h₁ := full_chain h hk ht hr hl hB hp k z F hF
  have h₂ := full_chain h hk ht hr hl hB hm k z F hF
  rw [spread_law hk ha le_rfl (mul_nonneg (Nat.cast_nonneg k) hr) u F
    (fun x y q => z*B < q - k*r*V + l/4 * |(x:ℝ)-y-ξ*(k*r)|)]
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω
  rintro ⟨y,hy,x,q,hq,hz⟩
  rcases lt_max_iff.mp (hz.trans_le (hq.penalty hω.1 hω.2 (l/4) V ξ)) with he | he
  · exact .inl ⟨y,hy,by linarith only [he]⟩
  · exact .inr ⟨y,hy,by linarith only [he]⟩

end TetrominoDeposition.Ages.Diagram
