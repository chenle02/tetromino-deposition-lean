/-
Le Chen. S6 insertion. Use the signed axis to enumerate a finite translated configuration.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ReadCode
public import TetrominoDeposition.Shells.Interior.CertFinite
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

def InBand (b : Band) (o : Origin) (X : AxisZ) (t : ℝ) (z : Tag) : Prop :=
  t ∈ Ioo (0:ℝ) b.span ∧ z.1 ∈ b.sites ∧ Launch X (o.1+t) (o.2+z.1,z.2)

lemma read_code (b : Band) (o : Origin) {X : AxisZ} (hx : RegularAxis X) :
    ∃ d, Proper b d ∧ ∀ t z, Holds d t z ↔ InBand b o X t z := by
  refine code_exists b (InBand b o X) ?_ ?_ (fun _ _ h => ⟨h.1,h.2.1⟩)
  · let T (i : ℤ) (e : Bool) :=
      {s ∈ Icc o.1 (o.1+b.span) | Launch X s (o.2+i,e)}
    have hf (i : ℤ) (e : Bool) : (T i e).Finite := Interior.cert_launch_finite hx _
    have hu : (⋃ i ∈ (b.sites : Set ℤ), ⋃ e, T i e).Finite :=
      b.sites.finite_toSet.biUnion fun i _ => Set.finite_iUnion (hf i)
    refine (hu.image (fun s => s-o.1)).subset ?_
    rintro t ⟨z,⟨hl,hr⟩,hi,hj⟩
    exact ⟨o.1+t,mem_iUnion₂.mpr ⟨_,hi,mem_iUnion.mpr
      ⟨_,⟨by linarith,by linarith⟩,hj⟩⟩,by simp⟩
  · intro t z w hz hw
    have he := Selected.launch_unique hx hz.2.2 hw.2.2
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Prod.ext (add_left_cancel h₁) h₂

end TetrominoDeposition.Shells.Insertion
