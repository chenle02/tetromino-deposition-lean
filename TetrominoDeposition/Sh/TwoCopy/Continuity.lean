/-
Le Chen. T:sh-order, W1–W3, IV.2 for two copies. Book, Chapter 20. Replacing the two ends
of an optimal connection. Adapted to the square cost from Sh.UprightShellsProofContinuity,
which adapts Shells.Variables.{ShortMove, ReplaceEnd, TwoEnds, Continuity}.
-/
module

public import TetrominoDeposition.Sh.TwoCopy.Minimum

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.Square

section ShortMove

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}
variable {C gap : ℝ}

lemma Regime.small_displacement (g : Regime D j X σ M U (δ*radius j)) (ht : δ*radius j ≤ t)
    (hδ : δ ≤ 1) : δ*D.S.W (radius j) ≤ D.S.W t := by
  have h0 := g.pos
  have hs := D.phys.upperWidth (D.threshold.trans g.floor)
    (mul_le_of_le_one_left (radius_pos j).le hδ)
  rw [div_mul_eq_div_div_swap,div_self (radius_pos _).ne',one_div] at hs
  have hd : 0 < δ := pos_of_mul_pos_left h0 (radius_pos _).le
  exact ((le_inv_mul_iff₀ hd).mp hs).trans (D.phys.W_mono h0 ht)

lemma Regime.changed (g : Regime D j X σ M U (δ*radius j)) (hδ : δ ≤ 1)
    (ht : δ*radius j ≤ t) (hT : δ*radius j ≤ T)
    (h₁ : T ≤ 2*t) (h₂ : t ≤ 2*T) :
    reserve σ M j T^4*D.S.W T + δ*D.S.W (radius j) ≤ reserve σ M j t^5*D.S.W t := by
  have f := g.ready ht
  have f' := g.ready hT
  have ha := (reserve_change j g.tune.pos g.margin.pos.le f'.ht0 f.ht0
    (by norm_num : (0:ℝ) ≤ 2) h₁ h₂).trans (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) g.tune.one).trans
      (Real.rpow_one _).le) f.hA0.le)
  have h₃ := mul_le_mul (pow_le_pow_left₀ f'.hA0.le ha 4)
    (width_ratio D f.ht f'.ht h₁) f'.hW.le (by have := f.hA0; positivity)
  refine (add_le_add h₃ (g.small_displacement ht hδ)).trans ?_
  rw [pow_succ _ 4]
  have hx := mul_le_mul_of_nonneg_right (g.margin.big.trans (g.above ht))
    (pow_nonneg f.hA0.le 4)
  linarith only [mul_le_mul_of_nonneg_right hx f.hW.le,
    mul_le_mul_of_nonneg_right (f.A_one 4) f.hW.le,f.hW]

lemma Frame.other_site (f : Frame D j X t A) {x y : ℤ}
    (h : nearSite (A^(D.N-2)*D.S.W t) x)
    (h' : |(y:ℝ)-x| ≤ A^5*D.S.W t) : nearSite (A^D.N*D.S.W t) y := by
  apply from_anchor h h'
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ f.hW.le
  have hg : D.k+2 ≤ D.N := D.gap
  have hk := D.k_large
  have hs := f.A_power (by omega : 5 ≤ D.N-2)
  have he := f.A_power (by omega : D.N-2+1 ≤ D.N)
  rw [pow_succ] at he
  linarith only [he,hs,mul_le_mul_of_nonneg_right f.hA8 (pow_nonneg f.hA0.le (D.N-2)),
    f.A_one (D.N-2)]

end ShortMove

section ReplaceEnd

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}
variable {C gap : ℝ}

lemma Regime.connected (g : Regime D j X σ M U u)
    (h : H ≤ M) (ha : IsLayer o a) (hb : IsLayer o b) (ht : u ≤ elapsed a b)
    (ha' : nearTime (H*radius j) a) (hb' : nearTime (H*radius j) b)
    (hv : nearSite (M*D.S.W (radius j)) x ∨ nearSite (M*D.S.W (radius j)) y)
    (hd : |(y:ℝ)-x| ≤ reserve σ M j (elapsed a b)^5*D.S.W (elapsed a b)) :
    ∃ q, Endpoints X o a b x y q ∧ Limited D (elapsed a b) (reserve σ M j (elapsed a b)) q := by
  have f := g.ready ht
  obtain ⟨h₁,h₂⟩ := fits_radius g h ha' hb' ht
  rcases hv with hx|hy
  · exact f.affordable f.small ha hb h₁ h₂ rfl (le_trans hx (g.sizeN ht le_rfl))
      (f.other_site (le_trans hx (g.size ht le_rfl)) hd) hd
  · exact f.affordable f.small ha hb h₁ h₂ rfl
      (f.other_site (le_trans hy (g.size ht le_rfl)) (by rw [abs_sub_comm];exact hd))
      (le_trans hy (g.sizeN ht le_rfl)) hd

lemma Regime.replace (g : Regime D j X σ M U (δ*radius j))
    (hH : H ≤ M) (hδ : δ ≤ 1) (bill : ShortBill D σ M δ η)
    (endp : EndPiece D j X o σ M (δ*radius j) p l r)
    (ha : IsLayer o a) (hb : IsLayer o b)
    (ha' : nearTime (H*radius j) a) (hb' : nearTime (H*radius j) b)
    (hv : nearSite (M*D.S.W (radius j)) x ∨ nearSite (M*D.S.W (radius j)) y)
    (dur : |elapsed a b - elapsed l r| ≤ δ*radius j)
    (disp : |(y:ℝ)-x| ≤ |displacement (p.restrict l r)| + δ*D.S.W (radius j)) :
    ∃ q, Endpoints X o a b x y q ∧
      q.anchorCost D.v ≤ (p.restrict l r).anchorCost D.v + η/2 * D.S.B (radius j) := by
  obtain ⟨lo,hi,f⟩ := endp
  have h₀ := g.pos
  obtain ⟨hl,hr⟩ := abs_le.mp dur
  have ht : δ*radius j ≤ elapsed a b := by linarith
  have hT : δ*radius j ≤ elapsed l r := by linarith
  have hd := disp.trans ((add_le_add (show _ ≤ _ from f.pace) le_rfl).trans
    (g.changed hδ ht hT (by linarith) (by linarith)))
  obtain ⟨q,hq,cost⟩ := g.connected hH ha hb ht ha' hb' hv hd
  have hb₁ := bill j (elapsed a b) (g.floor.trans ht) (by linarith only [hr,hi])
  have hb₂ := bill j (elapsed l r) f.ht (by linarith only [h₀,hi])
  have hlb := f.lower o _ f.valid f.fit.1 f.fit.2.1 f.fit.2.2 f.box
  have hn := f.error_small.trans hb₂
  have he := mul_le_of_le_one_right (mul_nonneg (pow_nonneg f.hA0.le 3) f.hB.le)
    (toll_one f.ht1 D.phys.decay_pos f.fit.2.2)
  have hh := mul_nonneg (by linarith [D.half] : 0 ≤ 1-D.ε)
    (D.shape.nonneg (p.restrict l r).duration (displacement (p.restrict l r)) f.ht0.le)
  unfold displacement at hh
  refine ⟨q,hq,?_⟩
  linarith only [le_trans cost hb₁,hlb,he,hn,hh]

end ReplaceEnd

section TwoEnds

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
    (m₁ : Minimum (Endpoints X o a b x y) D.v m)
    (m₂ : Minimum (Endpoints X o a' b' x' y') D.v m') :
    m' ≤ m + η*D.S.B (radius j) := by
  obtain ⟨p,⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩,rfl,h⟩ := optimum_of_least m₁
  obtain ⟨q,⟨⟨_,rfl,rfl⟩,rfl,rfl⟩,rfl,hq⟩ := optimum_of_least m₂
  obtain ⟨l,r,hl,hr,hlr,L,R⟩ := Bounds.ends w g floor hp one h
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

end TwoEnds

section Continuity

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}
variable {C gap : ℝ}

theorem Bounds.connections (w : Bounds D H K gap M C)
    (g : Regime D j X σ M U (δ*radius j))
    (hg : 2*(D.J*(2*δ)) < gap) (hδ : δ ≤ 1) (bill : ShortBill D σ M δ η)
    (o : ZeroOption) :
    Connections X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K gap (account D (M*C)) δ η := by
  have hlo := enough_gap D j hg
  have hm : δ*radius j ≤ gap*radius j := by
    linarith only [hlo,g.pos,mul_le_mul_of_nonneg_right D.shrink g.pos.le]
  intro a b x y pair
  refine ⟨Bounds.least w g hm pair,?_⟩
  intro a' b' x' y' pair' h₁ h₂ h₃ h₄ m m' h h'
  have hl := Bounds.compare w g hlo hδ bill pair pair' h₁ h₂ h₃ h₄ h h'
  rw [abs_sub_comm] at h₁ h₂ h₃ h₄
  have hr := Bounds.compare w g hlo hδ bill pair' pair h₁ h₂ h₃ h₄ h' h
  rw [abs_le]
  constructor <;> linarith only [hl,hr]

end Continuity

end TetrominoDeposition.Shells.Variables.Square
