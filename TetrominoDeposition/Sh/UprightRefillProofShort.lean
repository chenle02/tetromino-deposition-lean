/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. One connection bound, then control at that
allowance. Lower bounds allow excursions. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofLongBand
public import TetrominoDeposition.Sh.UprightRefillProofShellLinks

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
open Cell (AxisZ)
open Exchange.Moments (carry carry_site carry_on time_move)
open Shells.Variables (nearTime nearSite)
open Films (Sees)
variable {m : Counts}

variable {Q : Box} {n : Counts} {w : Bool → History}
  {D₀ C₁ δ ε A L δ₁ δ₂ v : ℝ} {o : Cut} {X : AxisZ}

lemma covers (h : Q.Original o m v D₀ C₁ δ ε w) (hr : 16 ≤ Q.r)
    {a : Layer} (ha : band Q.d Q.b.1 (22*Q.r) a) :
    nearTime (60*Q.r) (moveLayer (pivot Q.d (origin o)) a) ∧ time a ≤ 0 := by
  have ht := abs_le.mp h.1
  have hu := abs_le.mp ha.2
  constructor
  · apply near_pivot (D := 55*Q.r) _ (by linarith)
    exact ⟨ha.1,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · unfold age at hu
    linarith [h.2.2.2.1]

lemma covers_site (h : Q.Original o m v D₀ C₁ δ ε w) (hW : 1 ≤ Q.W)
    {x : ℤ} (hx : |(x:ℝ)-Q.b.2| ≤ Q.D*Q.W+1) :
    nearSite ((Q.D+2)*Q.W) (x-o.2) := by
  rw [nearSite,Int.cast_sub]
  linarith [abs_sub_le (x:ℝ) (Q.b.2:ℝ) (o.2:ℝ),h.2.1,abs_sub_comm (Q.b.2:ℝ) (o.2:ℝ)]

lemma short_of_swaps (h : Q.Original o m v D₀ C₁ δ ε w) (hr : 16 ≤ Q.r)
    (hW : 1 ≤ Q.W) (hB : 0 ≤ Q.B) (hA : 1 ≤ A) (hL : 1 ≤ L)
    (hx : Sees (pivot Q.d (origin o)) o.2 n X)
    (hc : Swaps.Connections X none v Q.r Q.W Q.B 60 (Q.D+2) 1 A δ₁ 1)
    (hp : Swaps.BoundedPaths X none v Q.r Q.W Q.B 60 (Q.D+2) A L δ₂ 1) :
    Short Q n v (A+L+1) := by
  let s := pivot Q.d (origin o)
  intro a b x y ha hb hi hj
  have ht := (covers h hr ha).1
  obtain ⟨hu,hb'⟩ := covers h hr hb
  have hxi := covers_site h hW hi
  have hyj := covers_site h hW hj
  have bound (p : History) (hv : p.Across X none (moveLayer s a) (moveLayer s b))
      (he : p.start = x-o.2) :
      -(L*Q.B) ≤ cost v p ∧
        (cost v p ≤ A*Q.B → Swaps.Controlled p none v (60*Q.r) (L*Q.W)
          (L*Q.B) (δ₂*Q.r) (1*Q.W)) := by
    have hf := hp p hv.1 (by rwa [hv.2.1]) (by rwa [hv.2.2]) (.inl (by rwa [he]))
    exact ⟨hf.1,hf.2.2⟩
  constructor
  · intro hgap
    have hs : Variables.Separated none Q.r Q.W 60 (Q.D+2) 1
        (moveLayer s a) (moveLayer s b) (x-o.2) (y-o.2) :=
      ⟨moveLayer_isLayer ha.1,moveLayer_isLayer hb.1,ht,hu,
        by rw [time_move,time_move]; linarith,hxi,hyj⟩
    obtain ⟨r,⟨q,⟨hq,hx',hy'⟩,he,-⟩,hbnd⟩ := (hc _ _ _ _ hs).1
    have hupp : cost v q ≤ A*Q.B := he.le.trans (abs_le.mp hbnd).2
    have hctrl := (bound q hq hx').2 hupp
    obtain ⟨p,hp,rfl⟩ := hx.recover hb' hq
    change p.start - o.2 = x - o.2 at hx'
    change (carry s o.2 p).site (moveLayer s p.last) = y - o.2 at hy'
    rw [carry_site] at hy'
    rw [Films.price] at hupp
    refine ⟨p,hp,sub_left_inj.mp hx',sub_left_inj.mp hy',
      hupp.trans (mul_le_mul_of_nonneg_right (by linarith) hB),?_⟩
    intro c hon
    have ht' : nearTime (60*Q.r) (moveLayer s c) := by
      have h1 : a ≤ c := hp.2.1 ▸ hon.2.1
      have h2 : c ≤ b := hp.2.2 ▸ hon.2.2
      exact abs_le.mpr ⟨(abs_le.mp ht).1.trans (Box.time_le (moveLayer_le.mpr h1)),
        (Box.time_le (moveLayer_le.mpr h2)).trans (abs_le.mp hu).2⟩
    have he' := hctrl.1 _ (carry_on hon) ht'
    rw [nearSite,carry_site,Int.cast_sub] at he'
    change |(p.site c:ℝ) - Q.b.2| ≤ _
    linarith [abs_sub_le (p.site c:ℝ) (o.2:ℝ) (Q.b.2:ℝ),h.2.1,
      show 0 ≤ A*Q.W by exact mul_nonneg (by linarith) (by linarith)]
  · intro p hq he _
    have hl := (bound _ (hx.across hb' hq) (by change p.start-o.2 = _; rw [he])).1
    rw [Films.price] at hl
    exact (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hB)).trans hl

end TetrominoDeposition.Sh.Upright.Refill
