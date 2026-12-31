/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.LoadLaw
public import TetrominoDeposition.Cell.Regroup

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {s t T : Time} {j : ℤ} {r k : ℕ}

def sideSite (j : ℤ) (side : Bool) (i : ℕ) (e : Bool) : ℤ :=
  let d := 2*(i:ℤ) + if e then 2 else 1
  if side then j+d else j-d

lemma sideSite_inj (j : ℤ) (side : Bool) :
    Injective (fun z : Σ _ : ℕ, Bool => sideSite j side z.1 z.2) := by
  rintro ⟨a,x⟩ ⟨b,y⟩
  cases side <;> cases x <;> cases y <;> simp [sideSite] <;> omega

def pairLoad (n : Counts) (s t : Time) (j : ℤ) (side : Bool) (i : ℕ) :=
  loadOn n s t {sideSite j side i false,sideSite j side i true}

lemma two_sites (j : ℤ) (side : Bool) (i : ℕ) :
    sideSite j side i false ≠ sideSite j side i true := by
  cases side <;> simp [sideSite]

lemma pair_load (n : Counts) (s t : Time) (j : ℤ) (side : Bool) (i : ℕ) :
    pairLoad n s t j side i = (n (sideSite j side i false) t - n (sideSite j side i false) s) +
      (n (sideSite j side i true) t - n (sideSite j side i true) s) := by
  rw [pairLoad,loadOn,Finset.sum_insert (by simpa using two_sites j side i),Finset.sum_singleton]

lemma pair_loads_indep (h : Clocks P N) (s t : Time) (j : ℤ) (side : Bool) :
    iIndepFun (fun i ω => pairLoad (N ω) s t j side i) P := by
  let F := fun x : Bool → Time → ℕ => (x false t - x false s) + (x true t - x true s)
  have hf : Measurable F := by unfold F; fun_prop
  have hi := regroup (K:=fun _ : ℕ => Bool) h.1 h.2.2.1 (sideSite j side)
    (sideSite_inj j side)
  simp only [pair_load]
  exact hi.comp (fun _ => F) (fun _ => hf)

end Competition

end TetrominoDeposition.Cell
