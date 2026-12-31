/-
Le Chen. Proof of D9 of plan (c), for L:mix-cut-radii: a radius is regular if the old field,
seen from a nearby origin, has the path estimates, and if with probability at least 9/10 the
refilled field seen from the same origin has them. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutRegular
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Mix

open Cell (AxisZ)
open Exchange
open Shells
open Shells.Count (Rewards whole price)
open Shells.Variables (BoundedPaths Connections)

variable {X₀ X : AxisZ} {v r w b T K L δ η N N' R s : ℝ} {z : ℤ} {l : Ordered.Offers}

/-- **A regular radius from the two fields.** G is the property of a good field. The witnesses are
first controlled in the old field, so their prescribed positions are near the origin of the
refilled one. -/
theorem regular_of_fields {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → AxisZ} {G : AxisZ → Prop}
    {T' A gap K' L₁ L₂ δ₁ η₁ δ₂ η₂ D₀ B B' t u e : ℝ} {y : ℤ} {p : Bool → History}
    (hG : ∀ Y, G Y → OfferedPaths Y none v r w b T K L δ η N' R ∧
      BoundedPaths Y none v r w b T' K' A L₁ δ₁ η₁ ∧
      Connections Y none v r w b T' K' gap L₂ δ₂ η₂)
    (hold : ∃ Y, SeenFrom s z Y X ∧ G Y)
    (hnew : P.real {ω | ¬ ∃ Y, SeenFrom s z Y
      (fillBox (u-6*r) (u+6*r) (cylinderSites w (cylinderRadius D₀ B) y) X (F ω)) ∧ G Y} ≤ 1/10)
    (hr : 0 < r) (hw : 1 ≤ w) (hb : 0 ≤ b) (hD₀ : 1 ≤ D₀)
    (hst : |t - s| ≤ r) (hut : |u - s| ≤ r) (hyz : |(y:ℝ)-z| ≤ w)
    (h0 : 0 ≤ s) (hsN : s ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N) (hrN : r ≤ N) (hN : N ≤ N')
    (hlow : 15*r ≤ u) (hhigh : u + 9*r ≤ N)
    (hl : ∀ k, |(l.site k:ℝ)-z| ≤ R) (hj : |(l.j:ℝ)-z| ≤ R) (he : e ≤ b)
    (hT : 56 ≤ T) (hK : D₀ ≤ K) (hL : L ≤ B) (hT' : 16 ≤ T') (hgap : gap ≤ 3)
    (hA : L₂ ≤ A) (hK₁ : cylinderRadius D₀ B + 2 ≤ K') (hK₂ : B ≤ K') (hL₁ : L₁ + 1 ≤ B')
    (hL₂ : L₂ + 1 ≤ B') (hp : CutPair N t e z X (rewards l) p) :
    RegularRadius P F v N r w b D₀ B B' η δ t u z y X (rewards l) p := by
  obtain ⟨Y₀,hs,hY⟩ := hold
  obtain ⟨hP,hBP,hC⟩ := hG Y₀ hY
  have first := regular_of_paths (P := (0 : Measure Ω)) (F := F) hs hr hw hb hD₀ hst hut hyz h0 hsN
    ht0 htN hrN hN hlow hhigh hl hj he hP hT hK hL hBP hC hT' hgap hA hK₁ hK₂ hL₁ hL₂ hp
    (by simp)
  obtain ⟨s1,s2⟩ := abs_le.mp hst
  obtain ⟨u1,u2⟩ := abs_le.mp hut
  have on (j : Bool) (c : Layer) (hc : IsLayer none c) (h1 : 0 ≤ time c) (h2 : time c ≤ N)
      (hc' : before (time c) ≤ c) (hc'' : c ≤ after (time c)) : (p j).On none c := by
    obtain ⟨_,⟨_,_,_,⟨hw',_⟩,_⟩,_⟩ := hp.slack j
    exact ⟨hc,hw'.2.1.trans_le ((Selected.before_mono h1).trans hc'),
      (hc''.trans (Selected.after_mono h2)).trans_eq hw'.2.2.symm⟩
  have pos (j : Bool) : |((p j).site (entryLayer u r):ℝ)-z| ≤ B*w ∧
      |((p j).site (leaveLayer u r):ℝ)-z| ≤ B*w := by
    have t1 : time (entryLayer u r) = u-15*r := rfl
    have t2 : time (leaveLayer u r) = u+9*r := rfl
    refine ⟨first.sites j _ (on j _ (.inl rfl) ?_ ?_ le_rfl
        (Diameter.splice_before_lt_after _).le) (abs_le.mpr ⟨?_,?_⟩),
      first.sites j _ (on j _ (.inr (.inl rfl)) ?_ ?_ (Diameter.splice_before_lt_after _).le
        le_rfl) (abs_le.mpr ⟨?_,?_⟩)⟩ <;> first | rw [t1] | rw [t2]
    all_goals linarith
  refine regular_of_paths hs hr hw hb hD₀ hst hut hyz h0 hsN
    ht0 htN hrN hN hlow hhigh hl hj he hP hT hK hL hBP hC hT' hgap hA hK₁ hK₂ hL₁ hL₂ hp
    (le_trans (measureReal_mono fun ω hω => ?_) hnew)
  rintro ⟨Y₁,hs₁,hY₁⟩
  obtain ⟨-,hB₁,hC₁⟩ := hG Y₁ hY₁
  exact hω (refilled_of_paths hs₁ hB₁ hC₁ hT' hgap hA hr hw hb hK₁ hK₂ hL₁ hL₂ hut hyz pos)

end TetrominoDeposition.Mix
