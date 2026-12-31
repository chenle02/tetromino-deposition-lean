/-
Le Chen. Splice the two short replacements to the unchanged middle path. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.ReplaceEnd

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}
variable {C gap : ℝ}

lemma Bounds.compare (w : Bounds D H K gap M C) (g : Regime D j X σ M U (δ*radius j))
    (floor : 2*(D.J*(2*(δ*radius j))) < gap*radius j)
    (hδ : δ ≤ 1) (bill : ShortBill D σ M δ η)
    {a' b' : Layer} {x' y' : ℤ} {m m' : ℝ}
    (one : PairAt D j o H K gap a b x y) (two : PairAt D j o H K gap a' b' x' y')
    (h₁ : |time a - time a'| ≤ δ*radius j) (h₂ : |time b - time b'| ≤ δ*radius j)
    (h₃ : |(x:ℝ)-x'| ≤ δ*D.S.W (radius j)) (h₄ : |(y:ℝ)-y'| ≤ δ*D.S.W (radius j))
    (m₁ : LeastCost (Endpoints X o a b x y) D.v ↑m)
    (m₂ : LeastCost (Endpoints X o a' b' x' y') D.v ↑m') :
    m' ≤ m + η*D.S.B (radius j) := by
  obtain ⟨p,⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩,rfl,h⟩ := optimum_of_least m₁
  obtain ⟨q,⟨⟨_,rfl,rfl⟩,rfl,rfl⟩,rfl,hq⟩ := optimum_of_least m₂
  obtain ⟨l,r,hl,hr,hlr,L,R⟩ := w.ends g floor hp one h
  obtain ⟨_,_,sl,sr,_⟩ := one
  obtain ⟨sa,sb,ta,tb,_,hx,hy⟩ := two
  have hw := mul_le_mul_of_nonneg_right w.km (D.phys.W_pos (radius_pos j)).le
  have hleft := cut_endpoints g.act.cut hp (on_first hp) hl hl.2.1
  have hright := cut_endpoints g.act.cut hp hr (on_last hp) hr.2.2
  have hmid := cut_endpoints g.act.cut hp hl hr hlr
  obtain ⟨i,ei,ci⟩ := g.replace w.hm hδ bill L sa hl.1 ta (inner_time sl sr hl)
    (y:=p.site l) (Or.inl (le_trans hx hw)) (by
      rw [elapsed,elapsed,sub_sub_sub_cancel_left]; exact h₁) (by
      rw [displacement,hleft.2.2,hleft.2.1,at_first hp]
      exact (abs_sub_le _ (p.start:ℝ) _).trans (add_le_add le_rfl h₃))
  obtain ⟨k,ek,ck⟩ := g.replace w.hm hδ bill R hr.1 sb (inner_time sl sr hr) tb
    (x:=p.site r) (Or.inr (le_trans hy hw)) (by
      rw [elapsed,elapsed,sub_sub_sub_cancel_right,abs_sub_comm]; exact h₂) (by
      rw [displacement,hright.2.2,hright.2.1,← show p.finish = p.site p.last from rfl]
      rw [abs_sub_comm,abs_sub_comm (p.finish:ℝ)]
      exact (abs_sub_le _ (p.finish:ℝ) _).trans (add_le_add le_rfl h₄))
  obtain ⟨w',hw',eq'⟩ := paste g.act.cut ei hmid ek D.v
  have he := hq w' hw'
  rw [eq'] at he
  rw [cost_three g.act.cut hp hl hr hlr]
  linarith only [he,ci,ck]

end TetrominoDeposition.Shells.Variables
