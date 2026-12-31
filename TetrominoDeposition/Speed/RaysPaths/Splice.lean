/-
Le Chen. Successful continuation forces a high score at a fixed output. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysPaths.Link

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace TetrominoDeposition.Speed.RaysPaths
open Graphical Cell Ages AffineTails

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

def high (u ν θ D j z : ℝ) (a t : Time) :=
  innerBad X.N X.B (u+θ) 0 0 (velocity X.law X.N (marks ∘ X.B) u + ν*θ)
    D (j+ν*((t:ℝ)-a)) z 0 a

lemma splice {u ν θ h A D W M j z : ℝ} {a t : Time} {m : ℕ} (hat : a ≤ t)
    (hh : 0 < h) (hθ : |θ| ≤ h/4) (ha : 0 < A) (hd : 1 ≤ D)
    (hw : 0 ≤ W) (hw' : W ≤ 2*D) (hm : (m:ℝ) ≤ M*D) (hz : 0 ≤ z)
    {ω : Ω} (hn : good (X.N ω)) (he : exactDepth (X.N ω)) :
    let g := velocity X.law X.N (marks ∘ X.B) u
    ω ∈ high X u ν θ D j (loss u ν h g A M + 2*z) a t →
    ω ∉ bad X u ν h D W A a t m ⌊j+ν*((t:ℝ)-a)⌋ ⌊j⌋ (width (reach h A) D) →
    ω ∈ firstEvent X.N X.B u ν h g W ⌊j⌋ z (t+m) := by
  intro g hprefix hgood
  let i := ⌊j⌋
  let L := width (reach h A) D
  have ht : a + (m:Time) ≤ t + m := add_le_add_left hat _
  let w : Window := ⟨(a+m,t+m),ht⟩
  obtain ⟨x,y,q,hy,hyy,hq,hval⟩ := hprefix
  simp only [innerW,NNReal.coe_zero,sub_zero,zero_div,zero_mul,add_zero] at hval
  have hs : -(A*D) ≤ winAffineScore X.law X.N X.B u ν 0 i w ω := by
    by_contra! hr
    apply hgood
    right
    change winAffineScore _ _ _ _ _ _ _ _ _ < _
    rw [wCT_eq ht]
    exact hr
  obtain ⟨s,k,hk,eq⟩ := max_witness_passage (w := w) (y := i) (u := u)
    (b := marks (X.B ω)) hn he
  have hupper := innerW_le_of_not_mem_innerBad
    (show ω ∉ innerBad X.N X.B u ν h g W i A (a+m) (t+m) from
      fun H => hgood (.inl (.inr H))) le_rfl (le_add_of_nonneg_right hw) hk
  have dt : ((t+(m:Time):Time):ℝ) - (a+(m:Time):Time) = (t:ℝ)-a := by
    rw [NNReal.coe_add, NNReal.coe_add]; ring
  unfold innerW at hupper
  rw [dt] at hupper
  unfold winAffineScore at hs
  rw [mul_zero,add_zero,add_zero,← eq] at hs
  change -(A*D) ≤ (k:ℝ) + u*((s:ℝ)-i) - (((t+(m:Time):Time):ℝ) - (a+(m:Time):Time))*g at hs
  rw [dt] at hs
  obtain ⟨hsd,hsl⟩ := straight hh hθ ha hw' hupper hs
  obtain ⟨hyL,hsL⟩ := in_band hh ha hd hy hyy hsd
  have hcon : (0 : WithBot ℤ) ≤ passage (X.N ω) (marks (X.B ω)) a (a+m) y s := by
    by_contra! h
    exact hgood (.inl (.inl (mem_iUnion₂.mpr ⟨y,hyL,mem_iUnion₂.mpr ⟨s,hsL,h⟩⟩)))
  have hL : (L:ℝ) ≤ (reach h A+1)*D := by
    have hpos : 0 < reach h A := by unfold reach; positivity
    have hc := Nat.ceil_lt_add_one (mul_nonneg hpos.le (zero_le_one.trans hd))
    unfold L width
    linarith
  have hl := link_geometry (u := u) (ν := ν) (g := g) hh hθ ha hd hm hL hyL hsL
  have hleg := (leg_mk (v := u+θ) hq.ge).join hn bot_le (le_add_right le_rfl)
    (leg_mk (q := 0) (by simpa using hcon))
  have hjoin := hleg.join hn bot_le ht (leg_mk hk.ge)
  have hv := leg_to_winAffineScore_le X.law X.N X.B u ν θ (a := 0) bot_le _ ω hn he hjoin
  rw [show (⟨(0,t+(m:Time)),bot_le⟩:Window) = initialWindow (t+m) from rfl,
    winAffineScore_initialWindow] at hv
  obtain ⟨x',q',hp',hwin⟩ := affineScore_max_witness X.law X.N X.B
    (u := u) (ν := ν) (θ := θ) (y := i) (s := t+m) hn he
  rw [hwin,NNReal.coe_zero,sub_zero,Int.cast_zero,zero_add,NNReal.coe_add,
    NNReal.coe_natCast] at hv
  refine ⟨0,x',i,q',bot_le,le_rfl,le_add_of_nonneg_right hw,hp',?_⟩
  rw [NNReal.coe_zero,sub_zero,NNReal.coe_add,NNReal.coe_natCast]
  have htlt : θ * ((x':ℝ)-i-ν*((t:ℝ)+m)) ≤ h/2 * |(x':ℝ)-i-ν*((t:ℝ)+m)| := (le_abs_self (θ * ((x':ℝ)-i-ν*((t:ℝ)+m)))).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (show |θ| ≤ h/2 by linarith) (abs_nonneg _))
  change (loss u ν h g A M + 2*z) * D < (q:ℝ) + (u+θ)*((x:ℝ)-y) -
    a*(g+ν*θ) at hval
  dsimp only [g] at hval hl hsl
  dsimp only [g]
  linarith only [hv,hl,hsl,hval,htlt,mul_le_mul_of_nonneg_left hw' hz]

end TetrominoDeposition.Speed.RaysPaths
