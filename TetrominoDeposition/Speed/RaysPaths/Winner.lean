/-
Le Chen. One maximizing route works simultaneously at all cuts. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysPaths.Cut
public import TetrominoDeposition.Speed.RaysPaths.Physical
public import TetrominoDeposition.Speed.AffineTails.BoxBound

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace TetrominoDeposition.Speed.RaysPaths
open Graphical Cell Ages AffineTails

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {l r u ν θ h D A M C T : ℝ} {s t : Time} {ω : Ω}

def radius (X : Diagram Ω) (u ν h A M : ℝ) :=
  8*(allowance u ν h (velocity X.law X.N (marks ∘ X.B) u) A M + 2*A)/h

lemma winner_cut {x z a b q : ℤ} (hn : good (X.N ω)) (hd : 1 ≤ D) (hh : 0 < h)
    (hθ : |θ| ≤ h/4) (hst : s ≤ t)
    (ha : a ∈ weightsAt (X.N ω) (marks (X.B ω)) 0 s x z)
    (hb : b ∈ weightsAt (X.N ω) (marks (X.B ω)) s t z 0)
    (hp : ω ∉ allHigh X u ν θ h D A M t)
    (hf : ω ∉ firstEvent X.N X.B u ν h (velocity X.law X.N (marks ∘ X.B) u) D 0 A t)
    (hq : q = a+b)
    (hw : -(A*D) ≤ (q:ℝ)+(u+θ)*(x:ℝ)-t*(velocity X.law X.N (marks ∘ X.B) u+ν*θ)) :
    |(z:ℝ)-ν*((t:ℝ)-s)| ≤ radius X u ν h A M * D := by
  rw [hq,Int.cast_add] at hw
  unfold radius
  rw [div_mul_eq_mul_div,le_div_iff₀ hh]
  linarith only [prefix_le hn hd hh hθ hst ha hp,suffix hn hd hθ hst hb hf,hw]

lemma winning_route (w : Rays.Piece X l r u ν h) (hθ : Rays.offset h θ) (hT : 0 ≤ T)
    (hn : good (X.N ω)) (he : exactDepth (X.N ω)) (hd : 1 ≤ D)
    (h1 : X.d*A ≤ C) (h2 : radius X (u/X.d) ((X.α:ℝ)*ν) (h/X.d) A M ≤ C)
    (hp : ω ∉ allHigh X (u/X.d) ((X.α:ℝ)*ν) (θ/X.d) (h/X.d) D A M (X.physical T))
    (hf : ω ∉ firstEvent X.N X.B (u/X.d) ((X.α:ℝ)*ν) (h/X.d)
      (velocity X.law X.N (marks ∘ X.B) (u/X.d)) D 0 A (X.physical T))
    (hw : -(A*D) ≤ affineScore X.law X.N X.B (u/X.d) ((X.α:ℝ)*ν) (θ/X.d) 0
      (X.physical T) ω) :
    Rays.inStrip X (u+θ) ν T (C*D) (C*D) 0 true ω := by
  obtain ⟨hh,_,hv⟩ := physical_piece w
  have hθ' := physical_offset w hθ
  obtain ⟨x,q,hq,hm⟩ := affineScore_max_witness X.law X.N X.B (u := u/X.d)
    (ν := (X.α:ℝ)*ν) (θ := θ/X.d) (y := 0) (s := X.physical T) hn he
  obtain ⟨cs,hr⟩ := ((passage_coe hn (zero_le : (0:Time) ≤ X.physical T)).mp hq).1
  rw [hm] at hw
  have hd' := zero_le_one.trans hd
  refine ⟨cs,x,0,q,hr,fun _ => ⟨rfl,?_⟩,?_,?_⟩
  · have hslab : X.slab 0 T = initialWindow (X.physical T) := by
      simp [Diagram.slab,Diagram.physical,moveWindow,initialWindow]
    unfold affineScore scoreFromZero at hm
    have hs := sub_left_inj.mp hm
    simp only [Function.comp_apply] at hs
    rw [← X.scaled_pay T (u+θ) x 0 q,Diagram.score,hslab,add_div,hs]
  · rw [phys_centre X _ T hT,add_div,hv _ (by linarith)]
    have hlow := mul_le_mul_of_nonneg_left hw X.d_pos.le
    linarith only [hlow,mul_le_mul_of_nonneg_right h1 hd']
  · intro s hs z later earlier a b hb ha _ hsum
    obtain ⟨hst,hage⟩ := phys_age X hs ν
    simp only [Int.cast_zero,sub_zero] at hw ⊢
    rw [← hage]
    exact (winner_cut hn hd hh hθ' hst ⟨earlier,ha⟩ ⟨later,hb⟩ hp hf hsum hw).trans
      (mul_le_mul_of_nonneg_right h2 hd')

end TetrominoDeposition.Speed.RaysPaths
