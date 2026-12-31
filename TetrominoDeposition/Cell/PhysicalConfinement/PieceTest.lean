/-
Le Chen. Simultaneous reward and signed displacement tests on a piece. Book, Chapter 16
(E:tt-strip).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Control
public import TetrominoDeposition.Cell.PhysicalExcess.GridMesh

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical PhysicalScaleRatio

open PhysicalExcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Bits} {w t : Time} {ε A z v b γ c D L e : ℝ}

def Upper (n : Counts) (a : Bits) (w t : Time) (z v b D A : ℝ) : Prop :=
  ∀ x y q : ℤ, q ∈ weightsAt n (marks a) w (w+t) x y → |(y:ℝ)-z| ≤ D*b^2 →
    ((q:ℝ)-(t:ℝ)*v)/b ≤ A

def Speed (n : Counts) (a : Bits) (w t : Time) (z v b L D e : ℝ) : Prop :=
  ∀ x y q : ℤ, q ∈ weightsAt n (marks a) w (w+t) x y → |(y:ℝ)-z| ≤ D*b^2 →
    -L ≤ ((q:ℝ)-(t:ℝ)*v)/b → ((x:ℝ)-y)/b^2 ≤ 1+e

/-- Width b², counting repeated mesh sites. The one-cut bound of B09
dominates each reward without the nonnegative displacement term. -/
lemma upper_budget (hb : 0 < b)
    (h : ∀ u : ℝ, Budget P ε (fun ω => Control (N ω) (M ω) w t u v b γ c A)) :
    Budget P ((gridCount D 4:ℝ)*ε) (fun ω => Upper (N ω) (M ω) w t z v b D A) := by
  have hh := budget_range (m := gridCount D 4) fun i _ => h (rightSite z D 4 b i)
  refine hh.mono le_rfl ?_
  intro ω ho x y q hq hy
  obtain ⟨i,hi,hle,hgap⟩ := grid_mesh (by norm_num : (0:ℝ) < 4) hb hy
  apply (ho i (Finset.mem_range.mp hi)).upper hq
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
  simpa using hgap

lemma speed_budget
    (h : P.real (physicalExcessSet N M v b w t z L D e) ≤ ε) :
    Budget P ε (fun ω => Speed (N ω) (M ω) w t z v b L D e) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  intro ω hn
  by_contra he
  apply hn
  intro x y q hq hy hu
  exact le_of_not_gt fun hd => he ⟨x,y,q,hq,hy,hu,hd⟩

end TetrominoDeposition.Cell.PhysicalConfinement
