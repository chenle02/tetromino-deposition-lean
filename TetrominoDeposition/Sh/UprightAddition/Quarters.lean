/-
Le Chen. T:sh-order, I11c. The actual upright decision payment and the shared-ring convention.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Payment
public import TetrominoDeposition.Sh.UprightAdditionTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Addition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Graphical

def quarters : A3.Payment where
  points := Bar.actionReward
  fixed := by
    rintro ⟨t,z,m⟩ ⟨t',z',m'⟩ h e
    change m = m' at h
    subst m'
    cases z with
    | none =>
      cases z' with
      | none => rfl
      | some u => cases e
    | some u =>
      cases z' with
      | none => cases e
      | some w =>
        have he : u.2 = w.2 := Option.some.inj e
        change weight (1,u.2) 0 m = weight (1,w.2) 0 m
        rw [he]
  stay := by
    rintro t ⟨i,e⟩
    change 0 ≤ weight (1,e) 0 0
    cases e <;> decide

lemma score_eq (v : ℝ) (p : History) : A3.score quarters v p = centred v p := by
  rw [centred,cost,neg_sub]
  rfl

/-- Two paths fail separation exactly when they use one tagged
departure at the same time. Their exits need not coincide. -/
lemma requirements_iff (v B W m u y b L h : ℝ) (X : AxisZ) :
    A3.Requirements quarters v B W m u y b L h X ↔ Requirements v B W m u y b L h X := by
  simp only [A3.Requirements,A3.Reaches,A3.Separate,A3.High,score_eq]
  constructor
  · rintro ⟨⟨p,hp,ha,hb,hc,hs⟩,upper,hn,low⟩
    refine ⟨⟨p,⟨hp,ha,hb,hc⟩,hs⟩,upper,?_,low⟩
    rintro p q ⟨hp,ha,hb,hc⟩ ⟨hq,hx,hy,hz⟩ hs ht
    by_contra hnone
    exact hn ⟨p,q,⟨hp,ha,hb,hc,hs⟩,⟨hq,hx,hy,hz,ht⟩,
      fun t z h₁ h₂ => hnone ⟨t,z,h₁,h₂⟩⟩
  · rintro ⟨⟨p,⟨hp,ha,hb,hc⟩,hs⟩,upper,joint,low⟩
    refine ⟨⟨p,hp,ha,hb,hc,hs⟩,upper,?_,low⟩
    rintro ⟨p,q,⟨hp,ha,hb,hc,hs⟩,⟨hq,hx,hy,hz,ht⟩,sep⟩
    obtain ⟨t,z,h₁,h₂⟩ := joint p q ⟨hp,ha,hb,hc⟩ ⟨hq,hx,hy,hz⟩ hs ht
    exact sep t z h₁ h₂

end TetrominoDeposition.Sh.Upright.Addition
