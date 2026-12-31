/-
Le Chen. The junction on a maximizing path. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JunctionTarget
public import TetrominoDeposition.Cell.SmallSetMomentClosure
public import TetrominoDeposition.Cell.MeanHinge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace Junction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {g : ℝ → ℝ} {h : TailParameters}
  {n : Counts} {b : Marks} {T d : Time} {x : ℤ} {a u ν p q R A S W w L : ℝ}

lemma first {X : Ω → ℝ} (hi : Integrable X P) (hh : 0 < S)
    (hj : Integrable (fun ω => (X ω)^2) P)
    (he : (∫ ω, (X ω)^2 ∂P) ≤ 12*S^2) :
    (∫ ω, |X ω| ∂P) ≤ 13*S := by
  have hu (x : ℝ) : |x| ≤ S+x^2/S := by
    have ht : |x| * S ≤ S^2+x^2 := by nlinarith [sq_nonneg (|x|-S),sq_abs x]
    rw [← sub_le_iff_le_add',le_div_iff₀ hh]
    linarith only [ht]
  have hc := integrable_const (μ:=P) S
  refine (integral_mono hi.abs (hc.add (hj.div_const S)) (fun ω => hu _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hc (hj.div_const _),integral_const,probReal_univ,one_smul,integral_div]
  calc
    _ ≤ S+12*S^2/S := by gcongr
    _ = _ := by field_simp; ring

lemma error (hm : MarkedClocks α P N M) (hh : h.Valid) (hq : 8 ≤ q)
    (ht : 1 ≤ (T:ℝ)) (hu : |u| < a) (hk : h.K ∈ usable P N M h a q) :
    let X := scoreError P N M T u 0
    let Y := heightScale h (velocity P N (marks ∘ M)) a u T 1
    Integrable (fun ω => |X ω|) P ∧ (∫ ω, |X ω| ∂P) ≤ 13*Y := by
  intro X Y
  have hi : Integrable X P := (Competition.score_int hm T 0 u).sub (integrable_const _)
  have hv := cell_convex hm
  have he := cell_even hm
  have hh' := smallSetMoment h hh _ hv he a u T q ((abs_nonneg _).trans_lt hu)
    hu ht hq Ω P X hi.aemeasurable (hk.2 T ht u hu 0)
  obtain ⟨_,hj,hs⟩ := hh'.2 0 (.inl rfl)
  have hp : 0 < Y := zero_lt_one.trans_le
    (root_exists (envelope_controlled hh hv he hu ht) (le_refl 1)).1
  simp only [sub_zero] at hj
  exact ⟨hi.abs,first hi hp hj (by simpa [X,Y,effectiveMass] using hs 1 le_rfl univ)⟩

end Junction

end TetrominoDeposition.Cell
