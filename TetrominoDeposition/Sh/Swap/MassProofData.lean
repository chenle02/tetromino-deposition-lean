/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassTarget
public import TetrominoDeposition.Sh.VacancyLaws.Trial
public import TetrominoDeposition.Ordered.Absorb

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

universe u

namespace Restore

variable {g : ℝ → ℝ} {S : Scales} {c₁ ρ ζ a : ℝ} {n : ℕ}

def data (n : ℕ) (ζ a : ℝ) (l : Ordered.Offers) : Cuts.Data :=
  ⟨n,(horizon ζ n).toNNReal,a,Cuts.ofOffers l,l.j,0⟩

lemma hor_one (hn : 1 ≤ (n:ℝ)) (hz : 0 < ζ) : (n:ℝ) ≤ horizon ζ n :=
  Real.self_le_rpow_of_one_le hn (by linarith)

lemma hor_time (hn : 1 ≤ (n:ℝ)) (hz : 0 < ζ) :
    ((horizon ζ n).toNNReal:ℝ) = horizon ζ n :=
  Real.coe_toNNReal _ (zero_le_one.trans (hn.trans (hor_one hn hz)))

lemma eta_pos (hs : S.Physical g) : 0 < Cuts.eta S :=
  lt_min hs.a_pos (by linarith [hs.b_lt])

lemma zeta (hr : Range S c₁ ρ ζ a) : ζ ∈ Ioo 0 (1/2) :=
  ⟨hr.2.1.1, hr.2.1.2.trans_lt (lt_min_iff.mp hr.1.2).1⟩

lemma early (hs : S.Physical g) (hr : Range S c₁ ρ ζ a) :
    a ≤ Cuts.eta S * (ρ/8) / 2 := by
  refine hr.2.2.2.trans ?_
  calc
    _ ≤ Cuts.eta S * (ρ/16) := mul_le_mul_of_nonneg_left (min_le_left _ _) (eta_pos hs).le
    _ = _ := by ring

lemma late (hs : S.Physical g) (hr : Range S c₁ ρ ζ a) (hn : 1 ≤ (n:ℝ))
    (l : Ordered.Offers) : (data n ζ a l).LateRegime S ζ := by
  refine ⟨hor_time hn hr.2.1.1,hr.2.2.2.trans ?_⟩
  change Cuts.eta S * _ ≤ Cuts.eta S * ζ / 8
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) (eta_pos hs).le

lemma allowed (hs : S.Physical g) (hr : Range S c₁ ρ ζ a) (hn : 1 ≤ (n:ℝ))
    {l : Ordered.Offers} (hl : l.allowed n (S.W n) a) :
    (data n ζ a l).Allowed S 4 (1/4) := by
  have hz := zeta hr
  refine ⟨hn,?_,?_,⟨hr.2.2.1.le,?_⟩,hl.1,?_⟩
  · exact (hor_one hn hz.1).trans_eq (hor_time hn hz.1).symm
  · change ((horizon ζ n).toNNReal:ℝ) ≤ (n:ℝ) ^ (4:ℝ)
    rw [hor_time hn hz.1]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hz.2] : 1+ζ ≤ 4)
  · refine hr.2.2.2.trans ?_
    rw [div_eq_mul_one_div (Cuts.eta S)]
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (by linarith [hz.2] : ζ/8 ≤ 1/4)) (eta_pos hs).le
  · intro i
    refine ⟨(hl.2 i).1,?_,(hl.2 i).2.2⟩
    refine le_trans (le_of_eq ?_) (hl.2 i).2.1
    change 1/4 * (n:ℝ)^(-a) * S.W n = _
    ring

lemma far_cutoff (C : ℝ) (hz : ζ < 1/2) :
    ∀ᶠ n : ℕ in atTop, C * horizon ζ n ≤ (n:ℝ) ^ (4:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (Ordered.absorb_power C
    (by linarith : 1+ζ < (4:ℝ)))

lemma witness_site {d : Cuts.Data} {m : Counts} {C P : ℝ}
    (hw : d.WitnessEvent m C P) {o : Cut} (ho : d.contributes m o) :
    |(o.2:ℝ)| ≤ C * d.T := by
  obtain ⟨p,_,hp,_⟩ := (hw.2 o ho).1.2
  obtain ⟨_,_,i,_,he,_⟩ := hp
  obtain ⟨hc,hl,hr⟩ := Vacancy.Observe.face_span d.T o.1
  have h := Vacancy.whole d.T
  exact (hw.1 _ ⟨h.1,hc,hl,hr⟩ ⟨hc,h.2.1,hr,le_rfl⟩).1 o.2
    (.inl (ne_of_eq_of_ne he WithBot.coe_ne_bot))

end Restore

end TetrominoDeposition.Sh.Swap
