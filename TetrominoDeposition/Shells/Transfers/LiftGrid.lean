/-
Le Chen. Place a free segment using the mesh of the enclosing band. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertJoint
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Transfers

open Cell (AxisZ)
open Interior

variable {a b l u : ℝ} {p : History} {X Y : AxisZ} {n : ℕ} {J : Finset ℤ}

lemma lift_grid (hX : RegularAxis X) (hp : p.Across X none (before l) (after u))
    (hf : p.Confined none (J : Set ℤ)) (hab : a < b) (hal : a ≤ l) (hub : u ≤ b)
    (hn : 0 < n) (hq : GridQuiet a b n X) (he : GridExact a b n J Y)
    (ha : Cell.Accepts true (pathCert a b n J p) (grid a b n J Y)) :
    ∃ f : ℝ → ℝ, Placed p Y a b f ∧ ∀ t ∈ certTimes p, |f t - t| ≤ (b-a)/n := by
  have h (t : ℝ) (ht : t ∈ certTimes p) :
      ∃ s ∈ Icc a b, |s-t| ≤ (b-a)/n ∧ ∀ w, Launch X t w → Launch Y s w := by
    obtain ⟨d,hd,rfl⟩ := ht
    obtain ⟨_,_,ht,z,hz,hi,hl⟩ := (loose_of_across hp).action d hd
    have hj : z.1 ∈ J := by
      rw [hi]
      exact hf _ (Selected.action_before hp.1 d hd).1
    obtain ⟨i,hi⟩ := grid_cover hab hn hq ⟨hal.trans ht.1,ht.2.trans hub⟩ hl
    let c : GridCoord n J := (i,⟨z.1,hj⟩,z.2)
    have hm : flagged a b p c := ⟨_,hi,d,hd,rfl,hz⟩
    obtain ⟨s,hs,hsz⟩ := (he c).mp (accepted_flagged ha hm)
    refine ⟨s,(grid_near hab i hs).1,?_,fun w hw => ?_⟩
    · obtain ⟨_,h₁,h₂⟩ := grid_near hab i hi
      change s ∈ Ioo (gridEdge a b n i) (gridEdge a b n (i.val+1)) at hs
      exact abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
    · rw [Selected.launch_unique hX hw hl]
      exact hsz
  choose! f h₁ h₂ h₃ using h
  refine ⟨f,⟨h₁,?_⟩,h₂⟩
  intro d hd z hz
  obtain ⟨_,_,_,w,hw,_,hl⟩ := (loose_of_across hp).action d hd
  rw [Option.some.inj (hz.symm.trans hw)]
  exact h₃ _ (certTimes_mem hd) _ hl

end TetrominoDeposition.Shells.Transfers
