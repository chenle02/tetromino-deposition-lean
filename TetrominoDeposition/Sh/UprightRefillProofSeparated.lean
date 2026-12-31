/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Nested tests. Adapted from Sh.Refill.Separated
(SQ2). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofRetained
public import TetrominoDeposition.Sh.UprightRefillProofSchedule

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

namespace Schedule

variable {S : Scales} {g : ℝ → ℝ} {γ σ : ℝ} {k i j : ℕ}
  {s : Schedule} {d : Data} {o : Cut} {m n : Counts} {p : Bool → History}

def Separated (s : Schedule) (S : Scales) (γ : ℝ) (k : ℕ) : Prop :=
  ∀ i j : ℕ, S.t₀ ≤ radius i → i+k ≤ j →
    1000*radius i ≤ radius j ∧ 8*radius i ≤ s.δ*radius j ∧
      s.C₆*S.B (radius i) ≤ γ*S.B (radius j) ∧ s.C₇*S.W (radius i) ≤ S.W (radius j) ∧
      (s.D+1)*S.W (radius i) ≤ S.W (radius j)

lemma separated (s : Schedule) (hs : S.Physical g) (hσ : 0 < σ) :
    ∃ (γ : ℝ) (k : ℕ), 0 < γ ∧ γ ≤ 1 ∧ 2*γ ≤ σ ∧ 0 < k ∧ s.Separated S γ k := by
  let u := min 1 (σ/2)
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨H,_,h⟩ := Box.separation_gain hs s.motion hu s.D s.C₆ s.C₇
  obtain ⟨k,hk,hgap⟩ := scale_gap H
  refine ⟨u,k,hu,min_le_left _ _,?_,hk,fun i j hi hj => h _ _ hi (hgap i j hj)⟩
  linarith [show u ≤ σ/2 from min_le_right _ _]

lemma Separated.pair (hs : S.Physical g) (h : s.Separated S γ k)
    (hg : γ ≤ 1) (hσ : 2*γ ≤ σ) (hi : S.t₀ ≤ radius i) (hij : i+k ≤ j)
    {L : ℝ} (hw : WitnessPair d m o L p)
    (hj : (boxAt d S s.D o (radius j)).Original o m s.v s.D₀ s.C₁ s.δ (s.w/40) p)
    (hi' : (boxAt d S s.D o (radius i)).Original o m s.v s.D₀ s.C₁ s.δ (s.w/40) p)
    (hf : ¬ Tests S d m o (radius j) s.D₀ γ γ s.w) :
    let Q := boxAt d S s.D o (radius j)
    let R := boxAt d S s.D o (radius i)
    (∀ t x, R.inside 0 t x → Q.inside 0 t x) ∧
    ∀ n, R.Keep m n s.C₆ s.C₇ p → Box.Fails Q n σ (s.w/20) := by
  obtain ⟨ht,hδ,h₆,h₇,hW⟩ := h i j hi hij
  have hr := Variables.radius_pos j
  have hu := Variables.radius_pos i
  have hw' := hs.W_pos hu
  have hy : |(o.2:ℝ)-(boxAt d S s.D o (radius i)).b.2| ≤ S.W (radius j) :=
    hi'.2.1.trans ((le_mul_of_one_le_left hw'.le (show 1 ≤ s.D+1 by linarith [s.margin])).trans hW)
  refine ⟨fun t x htx => ?_,fun n hk => ?_⟩
  · exact Box.cylinder_subset (Q := boxAt d S s.D o (radius j))
      (R := boxAt d S s.D o (radius i)) (o := o) hj.1 hi'.1 hj.2.1 hi'.2.1
      s.margin (hs.W_pos hr) hu ht hW htx
  · exact hk.fail rfl hj hw hr (hs.W_pos hr) (hs.pos _ hr) rfl rfl
      s.margin₀ s.margin₁ s.margin hy h₆ h₇ hu ht hδ hi'.1 hg hσ hf

end Schedule

end TetrominoDeposition.Sh.Upright.Refill
