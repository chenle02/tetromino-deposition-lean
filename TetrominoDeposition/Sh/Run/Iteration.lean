/-
Le Chen. P:sh-chord A2, Chapter 20. General marks. Adapted from Cell/LinkExtension,
LinkSchedule and LinkIteration.
-/
module

public import TetrominoDeposition.Sh.Run.Terminal
public import TetrominoDeposition.Sh.Run.Scale
public import TetrominoDeposition.Cell.SpeedConvex

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Run

open Graphical Cell Cell.Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C K L : ℝ}

def failure (N : Ω → Counts) (M : Ω → Marks) (v : ℝ → ℝ) (V : ℝ)
    (l : Time) (x y : ℤ) (C : ℝ) := markMissed N M l x y (linkValue v V l x y C)

lemma advance [IsProbabilityMeasure μ] (hc : Inputs μ P N M)
    (hflo : ∀ w, chordClock μ*|w| - L ≤ velocity P N M w)
    (hK : 1 ≤ K) (hlip : ∀ x y, |velocity P N M x - velocity P N M y| ≤ K*|x-y|)
    (hlim : chordClock μ ≤ K)
    (hf : Tests P N M V (θ*h) B D) (hD : 0 ≤ D)
    (hV : 1 < V) (hg : 0 < g) (hv : velocity P N M 0 + L ≤ g*(V-1))
    (hb : b+g ≤ chordClock μ) (hθb : 4*θ*K ≤ b)
    (hl : 0 < (l:ℝ)) (hh : 0 < h) (hh' : 2*h ≤ (l:ℝ))
    (hθ : 0 < θ) (hθ' : θ ≤ 1/13) (hr : 0 < r) (hr' : r ≤ 1) (hk : 12*K*θ*l*r ≤ h)
    (hd : (d:ℝ) = θ*l) (hu : (u:ℝ) = (1-θ)*l)
    (h₁ : 1 ≤ (d:ℝ)) (h₂ : (d:ℝ) ≤ B) (h₃ : b*u + 12*θ*h/r ≤ a*u)
    (hE : 0 ≤ E) (x y : ℤ) (hx : |(x:ℝ)-y| ≤ b*l) :
    let v := velocity P N M
    (∀ z : ℤ, |(x:ℝ)-z| ≤ a*u → P.real (failure N M v V u x z C) ≤ E) →
      P.real (failure N M v V l x y (h+C)) ≤ 4*D+E := by
  intro v ih
  have ht : u+d = l := by
    apply NNReal.eq
    rw [NNReal.coe_add,hu,hd]
    ring
  have hs : ∀ w, (b+g)*|w| - L ≤ v w := fun w =>
    (sub_le_sub (mul_le_mul_of_nonneg_right hb (abs_nonneg w)) le_rfl).trans (hflo w)
  obtain ⟨p,hp,U,hU,hw,hsafe⟩ := safe (v:=v) (speed_convex hc .output) hK hlip
    hV hg hv hs (by linarith) hθb hl hx hh hh' hθ hθ' hr hr' hk
  obtain ⟨hi,hm⟩ := winner_fresh hc u d y p
  have hb' := four_bound hc hf h₁ h₂ u y hw hU hp hD
  simp only [failure,as_failed] at ih ⊢
  refine extend hc zero_le (le_self_add.trans_eq ht)
    (G:=fun z => |(x:ℝ)-z| ≤ a*u) (U:=fun z => linkValue v V u x z C)
    hi hm hE ih hb' ?_
  filter_upwards [winner_score hc u d y p U (θ*h)] with ω hn hb'
  obtain ⟨k,hw',hlo,hup⟩ := hn hb'
  rw [ht] at hw'
  rw [hd] at hlo hup
  let z := winner N M u d y p ω
  obtain ⟨hcost,hspeed⟩ := hsafe k ((z:ℝ)-y) hlo hup
  rw [show (x:ℝ)-y-((z:ℝ)-y) = (x:ℝ)-z by ring,← hu] at hcost hspeed
  refine ⟨hspeed.trans h₃,k,hw',?_⟩
  change linkValue v V l x y (h+C) ≤ (k:ℝ)+linkValue v V u x z C
  unfold linkValue
  linarith only [hcost]

lemma tick [IsProbabilityMeasure μ] (hc : Inputs μ P N M)
    (hflo : ∀ w, chordClock μ*|w| - L ≤ velocity P N M w)
    (hK : 1 ≤ K) (hlip : ∀ x y, |velocity P N M x - velocity P N M y| ≤ K*|x-y|)
    (hlim : chordClock μ ≤ K)
    (hf : Tests P N M V (θ*h) B D) (hD : 0 ≤ D)
    (hV : 1 < V) (hg : 0 < g) (hv : velocity P N M 0 + L ≤ g*(V-1))
    (hb : b+g ≤ chordClock μ) (hθb : 4*θ*K ≤ b)
    (hh : 0 < h) (hh' : 2*h ≤ (l:ℝ))
    (hθ : 0 < θ) (hθ' : θ ≤ 1/13) (hr : 0 < r) (hr' : r ≤ 1) (hk : 12*K*θ*l*r ≤ h)
    (hu : (u:ℝ) = (1-θ)*l)
    (h₁ : 1 ≤ θ*l) (h₂ : (l:ℝ) ≤ B) (h₃ : 12*θ*h/r ≤ ξ*u)
    (hE : 0 ≤ E) (x y : ℤ) (hx : |(x:ℝ)-y| ≤ b*l) :
    let v := velocity P N M
    (∀ z : ℤ, |(x:ℝ)-z| ≤ (b+ξ)*u → P.real (failure N M v V u x z C) ≤ E) →
      P.real (failure N M v V l x y (h+C)) ≤ 4*D+E := by
  have hl : 0 < (l:ℝ) := by linarith
  exact advance hc hflo hK hlip hlim hf hD hV hg hv hb hθb hl hh hh' hθ hθ' hr hr' hk
    (d:=⟨θ*l,(mul_pos hθ hl).le⟩) rfl hu h₁
    ((mul_le_of_le_one_left hl.le (by linarith : θ ≤ 1)).trans h₂)
    (by linarith only [h₃]) hE x y hx

lemma iterate [IsProbabilityMeasure μ] (hc : Inputs μ P N M)
    (hflo : ∀ w, chordClock μ*|w| - L ≤ velocity P N M w)
    (hK : 1 ≤ K) (hlip : ∀ x y, |velocity P N M x - velocity P N M y| ≤ K*|x-y|)
    (hlim : chordClock μ ≤ K)
    (hf : Tests P N M V (θ*h) B D) (hD : 0 ≤ D)
    (hV : 1 < V) (hg : 0 < g) (hv : velocity P N M 0 + L ≤ g*(V-1))
    (hθ : 0 < θ) (hθ' : θ ≤ 1/13) (hh : 0 < h) (hξ : 0 ≤ ξ)
    (hθb : 4*θ*K ≤ b) (ht : (t:ℝ) ≤ B) (j : ℕ) (hb : b+j*ξ+g ≤ chordClock μ)
    (h₀ : 1 ≤ (linkTime θ t j:ℝ)) (he : 2*(θ*h) ≤ g*linkTime θ t j)
    {R : ℝ} (hlR : (linkTime θ t j:ℝ) ≤ R) (hR : Real.exp (-R) ≤ D)
    (hterm : (linkTime θ t j:ℝ)*velocity P N M 0 + 400*R ≤ C)
    (hs : ∀ i < j, let l : ℝ := linkTime θ t i
                   2*h ≤ l ∧ 1 ≤ θ*l ∧
                   ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 12*K*θ*l*r ≤ h ∧
                     12*θ*h/r ≤ ξ*((1-θ)*l))
    (x y : ℤ) (hx : |(x:ℝ)-y| ≤ b*t) :
    let v := velocity P N M
    P.real (failure N M v V t x y (j*h+C)) ≤ (4*j+4)*D := by
  intro v
  let dur := linkTime θ t
  have run : ∀ i ≤ j, ∀ z : ℤ, |(x:ℝ)-z| ≤ (b+i*ξ)*(dur i) →
      P.real (failure N M v V (dur i) x z (((j:ℝ)-i)*h+C)) ≤ (4*((j:ℝ)-i)+4)*D := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      intro z hz
      rw [sub_self,mul_zero,zero_mul,zero_add,zero_add]
      refine terminal hc hflo hf hD (by linarith) hv h₀
        ((link_time_bound hθ hθ' t j).trans ht) he
        (hz.trans (mul_le_mul_of_nonneg_right (by linarith) (dur j).2)) hlR hR ?_
      unfold linkValue
      have hbv := best_zero (v:=v) (speed_convex hc .output) (by linarith : 0 < V)
        (dur j) ((x:ℝ)-z)
      change (dur j:ℝ)*v 0 + 400*R ≤ C at hterm
      linarith only [hterm,hbv]
    | of_succ i hi ih =>
      intro z hz
      obtain ⟨hh',h₁,r,hr,hr',hk,h₃⟩ := hs i hi
      have hi' : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
      have hi'' : (i:ℝ) ≤ j := by linarith
      have h₄ := mul_le_mul_of_nonneg_right hi'' hξ
      have h₅ : 0 ≤ (i:ℝ)*ξ := by positivity
      have hu := link_time_step hθ' t i
      have hv' : 0 ≤ (4*((j:ℝ)-↑(i+1 : ℕ))+4)*D := by
        push_cast
        exact mul_nonneg (by linarith) hD
      rw [show ((j:ℝ)-i)*h+C = h+(((j:ℝ)-↑(i+1 : ℕ))*h+C) by push_cast; ring,
        show (4*((j:ℝ)-i)+4)*D = 4*D+(4*((j:ℝ)-↑(i+1 : ℕ))+4)*D by push_cast; ring]
      refine tick hc hflo hK hlip hlim hf hD hV hg hv (by linarith) (by linarith) hh hh' hθ hθ'
        hr hr' hk hu h₁ ((link_time_bound hθ hθ' t i).trans ht) (ξ:=ξ)
        (by rw [hu]; exact h₃) hv' x z hz ?_
      rw [show b+(i:ℝ)*ξ+ξ = b+↑(i+1 : ℕ)*ξ by push_cast; ring]
      exact ih
  simpa [dur] using run 0 (Nat.zero_le j) y (by simpa [dur] using hx)

end TetrominoDeposition.Sh.Link.Run
