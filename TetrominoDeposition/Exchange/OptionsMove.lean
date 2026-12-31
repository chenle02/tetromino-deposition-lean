/-
Le Chen. The connections of the centred system, carried to a centre (s,y). Book, Chapter
16.
-/
module

public import TetrominoDeposition.Exchange.OptionsLinks
public import TetrominoDeposition.Exchange.PathShift
public import TetrominoDeposition.Shells.Interior.SpatialValid
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Interior

variable {X Y : AxisZ} {v b w C s : ℝ} {y i k : ℤ} {a c : Layer}

/-- X is the system Y seen from the time s and the site y. -/
def SeenFrom (s : ℝ) (y : ℤ) (X Y : AxisZ) : Prop :=
  ∀ t i e, Launch Y (t+s) (i+y,e) ↔ Launch X t (i,e)

def carry (s : ℝ) (y : ℤ) (p : History) : History := movePath s (shiftPath (-y) p)

lemma carry_site (p : History) (d : Layer) :
    (carry s y p).site (moveLayer s d) = p.site d + y := by
  rw [carry,movePath_site,shift_site,sub_neg_eq_add]

lemma carry_reward (p : History) : (carry s y p).reward = p.reward := by
  rw [carry,movePath_reward,shift_reward]

lemma carry_duration (p : History) : (carry s y p).duration = p.duration := by
  change (time p.last + s) - (time p.first + s) = time p.last - time p.first
  ring

lemma carry_across (h : SeenFrom s y X Y) {p : History} (hp : p.Across X none a c) :
    (carry s y p).Across Y none (moveLayer s a) (moveLayer s c) := by
  refine movePath_across (X := shiftAxis (-y) X) ((shift_across (-y)).mpr hp) ?_
  intro t i e _ _
  have h1 := h t (i + -y) e
  have h2 := shift_launch (X := X) (-y) i t e
  rw [neg_add_cancel_right] at h1
  exact h1.trans h2.symm

/-- A connection of the centred system is one at the centre. -/
theorem link_carry (h : SeenFrom s y X Y) (hl : Count.Link v b w C 0 X a c i k) :
    Count.Link v b w C y Y (moveLayer s a) (moveLayer s c) (i+y) (k+y) := by
  obtain ⟨p,⟨hp,h1,h2⟩,hs,hc⟩ := hl
  have hq := carry_across h hp
  refine ⟨carry s y p,⟨hq,?_,?_⟩,?_,?_⟩
  · change p.start - -y = _; rw [h1,sub_neg_eq_add]
  · rw [History.finish]
    change (carry s y p).site (moveLayer s p.last) = _
    rw [carry_site]; exact congrArg (· + y) h2
  · intro d hd
    have e : moveLayer s (moveLayer (-s) d) = d := moveLayer_neg'
    have hd' : p.On none (moveLayer (-s) d) := by
      refine ⟨moveLayer_isLayer hd.1,?_,?_⟩
      · exact (moveLayer_le (s := s)).mp (e.symm ▸ hd.2.1)
      · exact (moveLayer_le (s := s)).mp (e.symm ▸ hd.2.2)
    have := hs _ hd'
    rw [← e,carry_site]
    simpa [siteWindow] using this
  · unfold History.cost at hc ⊢
    rwa [carry_reward,carry_duration]

end TetrominoDeposition.Exchange
