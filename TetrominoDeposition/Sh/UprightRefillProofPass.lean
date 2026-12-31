/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. The same short tests on the two arrays give links
and all lower bounds. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofControls

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ Copies)
open Films (Accepted Sees Success)
variable {U : Variables.Readers} {G : ℝ → Set Copies} {θ Z : ℝ} {S : Scales}
  {v ρ D₀ D C₁ A L δ ε δ₁ δ₂ n : ℝ} {j : ℕ}
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}
  {o : Cut} {d : Data} {b : ℝ} {w : Bool → History} {m : Counts} {g : ℝ → ℝ}

def boxes (d : Data) (S : Scales) (D : ℝ) (z : ℤ × ℤ) (j : ℕ) :=
  boxAt d S D (snapped z) (radius j)

lemma placed {z : ℤ × ℤ} (ho : origin o = z) :
    boxes d S D z j = boxAt d S D o (radius j) :=
  (same_box (to_origin ho).2.2).symm

lemma Controls.pass (hc : Controls U G S θ Z v ρ D₀ D C₁ A L δ ε δ₁ δ₂ d.n)
    (hs : S.Physical g) (hD : C₁+4 ≤ D) (hA : 1 ≤ A) (hL : 1 ≤ L)
    (hj : j ∈ scales ρ d.n) (hr : Ready d S o (radius j) b)
    (ho : (boxAt d S D o (radius j)).Original o m v D₀ C₁ δ ε w)
    {x : Copies} (ha : Accepted U G θ Z j x) {n' : Counts}
    (hx : Sees (pivot d (origin o)) o.2 n' x.1) :
    (boxAt d S D o (radius j)).Pass n' v (A+L+1) w := by
  have ht : 0 < radius j := by linarith [hr.radius]
  obtain ⟨-,h1,h2⟩ := hc j hj x ha
  exact pass_of_short ho ht hr.width hD
    (short_of_swaps ho hr.radius hr.width (hs.pos _ ht).le hA hL hx h1 h2)

lemma Controls.works (hc : Controls U G S θ Z v ρ D₀ D C₁ A L δ ε δ₁ δ₂ d.n)
    (hs : S.Physical g) (hD₀ : 1 ≤ D₀) (hD : C₁+4 ≤ D) (hA : 1 ≤ A) (hL : 1 ≤ L)
    (hj : j ∈ scales ρ d.n) (hr : Ready d S o (radius j) b)
    (hw : WitnessPair d m o b w)
    (hu : Usually P (fun y => Success U G θ Z (boxes d S D (origin o))
      (pivot d (origin o)) o.2 j m (N y))) :
    let Q := boxAt d S D o (radius j)
    Q.Original o m v D₀ C₁ δ ε w ∧ Q.Links m v (A+L+1) w ∧
      Q.Works P N m v (A+L+1) w := by
  intro Q
  obtain ⟨_,hm,-,x,hx,-,-,ha,-⟩ := hu.one
  have ho : Q.Original o m v D₀ C₁ δ ε w := hr.original hD₀ hm hx (hc j hj x ha).1 hw
  refine ⟨ho,(hc.pass hs hD hA hL hj hr ho ha hx).1,?_⟩
  obtain ⟨E,he,hp,hu'⟩ := hu
  refine ⟨E,he,hp,fun y hy => ?_⟩
  obtain ⟨-,hy',x,hx,hy'',hpatch,-,ha'⟩ := hu' y hy
  rw [placed (o := o) rfl] at hpatch ha'
  obtain ⟨hf,hex,hfill⟩ := hpatch.filling (show 0 ≤ radius j by linarith [hr.radius])
    hm hy' hx hy''
  exact ⟨hf,hex,fun n hn => hc.pass hs hD hA hL hj hr ho ha' (hfill n hn)⟩

end TetrominoDeposition.Sh.Upright.Refill
