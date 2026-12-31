/-
Le Chen. A short flat path with controlled loss and displacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ThroughTail
public import TetrominoDeposition.Ages.SpreadLaw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {a c C u T t r p z γ M L θ cap H k K B P D ξ l R m A : ℝ} {n : ℕ}

variable {ν : Measure (Profile ℝ)} {ω : Ω} {i : ℤ} {q : ℝ}

lemma flat_pass_failure (h : LineInput.{v}) (hk : X.KernelInput)
    (ht : X.Tails k K 0 t l D 0) (hp : p ∈ Icc 0 t) (hl : 0 < l) (hD : 0 < D)
    (z : ℝ) (hz : 1 ≤ z) :
    X.law.real {ω | ∃ x q, X.HasScore 0 p 0 x 0 ω q ∧ p*X.speed 0-z*D ≤ q ∧
        l*|(x:ℝ)| ≤ 4*z*D}ᶜ ≤ 3*K*Real.exp (-k*z) := by
  let U := fun a => {ω | ∃ x q, X.HasScore a p 0 x 0 ω q ∧
    z*D < q-p*X.speed 0 + (l/2)*|(x:ℝ)|}
  have hs : X.law.real (U 0) = X.law.real (U (t-p)) := by
    simpa only [U,Finset.mem_singleton,exists_eq_left] using
      spread_law hk le_rfl (sub_nonneg.mpr hp.2) hp.1 0 {0}
        (fun x _ q => z*D < q-p*X.speed 0+(l/2)*|(x:ℝ)|)
  have he : X.law.real (U 0) ≤ K*Real.exp (-k*z) := by
    rw [hs]
    refine (measureReal_mono ?_).trans
      ((ht t le_rfl z hz).1 0 0 le_rfl (by rw [sub_self]; exact (div_pos hD hl).le))
    rintro ω ⟨x,q,hq,hb⟩
    refine ⟨p,hp,0,⟨le_rfl,le_rfl⟩,x,q,hq,?_⟩
    simpa only [Int.cast_zero,sub_zero,zero_mul] using hb
  have ht' := through_tail h hk ht hp hl hD z hz
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add he ht').trans_eq (by ring)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hk.1] with ω hω hn
  by_contra hn'
  obtain ⟨hu,hv⟩ := not_or.mp hn'
  have hb : |X.score 0 p 0 0 ω-p*X.speed 0| ≤ z*D := not_lt.mp hv
  obtain ⟨x,hx⟩ := score_winner (X := X) hω.1 hω.2 0 p 0 0
  have hx' : X.score 0 p 0 0 ω-p*X.speed 0+(l/2)*|(x:ℝ)| ≤ z*D :=
    le_of_not_gt fun hg => hu ⟨x,_,hx,hg⟩
  have hlo := (abs_le.mp hb).1
  exact hn ⟨x,_,hx,by linarith only [hlo],by linarith only [hlo,hx']⟩

end Diagram

end TetrominoDeposition.Ages
