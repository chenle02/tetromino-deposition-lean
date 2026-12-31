/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. Short returns,
tolerances and thresholds. Adapted from Shells.Variables, modules Return, Accuracy, Eventual.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofContinuity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

section Return

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}
variable {C gap : ℝ}

lemma Regime.return_path (g : Regime D j X σ M U (h*radius j))
    (hk : K ≤ M) (hh : h ≤ δ) (hη : 0 < η)
    (bill : ShortBill D σ M δ (min η 1)) (hi : nearSite (K*D.S.W (radius j)) i)
    (ha : IsLayer o a) (hb : IsLayer o b) (hta : time a = -(h*radius j)) (htb : time b = h*radius j) :
    ∃ p, Endpoints X o a b i i p ∧ p.uprightCost D.v ≤ min η 1*D.S.B (radius j) := by
  have he : elapsed a b = 2*(h*radius j) := by rw [elapsed,hta,htb];ring
  have ht : h*radius j ≤ elapsed a b := by rw [he];linarith only [g.pos]
  have f := g.ready ht
  have h₁ := ht.trans (le_mul_of_one_le_left f.ht0.le (f.A_one D.N))
  obtain ⟨p,hp,cost⟩ := f.same_site f.small ha hb ((neg_le_neg h₁).trans_eq hta.symm)
    (htb.le.trans h₁) rfl (le_trans hi (g.sizeN ht hk))
  have h₂ := mul_le_mul_of_nonneg_right hh (radius_pos j).le
  have h₃ : elapsed a b ≤ (2*D.J+1)*δ*radius j := by
    rw [he,mul_assoc (2*D.J+1)]
    linarith only [g.pos,h₂,mul_le_mul_of_nonneg_right D.shrink (g.pos.le.trans h₂)]
  have h₄ := bill j _ f.ht h₃
  exact ⟨p,hp,cost.trans (f.error_small.trans (h₄.trans
    (mul_le_mul_of_nonneg_right (by linarith [lt_min hη zero_lt_one])
      (D.phys.pos _ (radius_pos _)).le)))⟩

lemma confine_return (hp : Endpoints X o a b i i p)
    (hta : time a = -(h*radius j)) (htb : time b = h*radius j)
    (hh : h ≤ H) (hs : 0 < h*radius j)
    (hc : Sh.Upright.Swaps.Controlled p o R (H*radius j) A B ((2*δ)*radius j) (η*D.S.W (radius j)))
    (ht : h ≤ δ) : p.Confined o (siteWindow i (η*D.S.W (radius j))) := by
  rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,_⟩
  have hf := mul_le_mul_of_nonneg_right hh (radius_pos j).le
  have hl : nearTime (H*radius j) p.first := by
    rwa [nearTime,hta,abs_neg,abs_of_pos hs]
  have hr : nearTime (H*radius j) p.last := by rwa [nearTime,htb,abs_of_pos hs]
  intro c hd
  have h1 := (hc.2 p.first c (on_first hp) hd hd.2.1 hl (inner_time hl hr hd)).2
  rw [at_first hp] at h1
  exact h1 (by rw [mul_assoc]; linarith [time_mono hd.2.2,
    mul_le_mul_of_nonneg_right ht (radius_pos j).le])

theorem Regime.returns (g : Regime D j X σ M U (h*radius j))
    (hk : K ≤ M) (hh : h ≤ δ) (hη : 0 < η)
    (bill : ShortBill D σ M δ (min η 1))
    (res : Resolution D M (2*δ) η) (o : ZeroOption) :
    Sh.Upright.Swaps.Returns X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j)) K h η := by
  intro i hi a b ha hb hta htb
  obtain ⟨p,hp,price⟩ := g.return_path hk hh hη bill hi ha hb hta htb
  have hδ : 0 < δ := by linarith [res.pos]
  have hl : h ≤ 1 := by linarith [res.one]
  have ht := mul_le_mul_of_nonneg_right hh (radius_pos j).le
  have h₁ : D.L ≤ (2*δ)*radius j :=
    g.floor.trans (ht.trans (mul_le_mul_of_nonneg_right (by linarith) (radius_pos _).le))
  have h₂ := mul_le_mul_of_nonneg_right hl (radius_pos j).le
  have hfa : nearTime (1*radius j) p.first := by
    rw [nearTime,hp.1.2.1,hta,abs_neg,abs_of_pos g.pos];exact h₂
  have hfb : nearTime (1*radius j) p.last := by
    rw [nearTime,hp.1.2.2,htb,abs_of_pos g.pos];exact h₂
  have hv := bounded_at g.act g.large res h₁ g.margin.head le_rfl
    (by linarith [g.margin.big]) hk g.margin.one o p hp.1.1 hfa hfb (Or.inl (hp.2.1.symm ▸ hi))
  have ht' : p.duration ≤ 2*δ*radius j := by
    rw [History.duration,hp.1.2.1,hp.1.2.2,hta,htb,mul_assoc]
    linarith only [ht]
  have hb₀ := (D.phys.pos _ (radius_pos j)).le
  have hc := hv.2.2 (price.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hb₀))
  refine ⟨p,hp,abs_le.mpr ⟨hv.2.1 ht',price.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hb₀)⟩,?_⟩
  exact confine_return hp hta htb hl g.pos hc hh

end Return

section Accuracy

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}
variable {δ η σ θ K H U G : ℝ}
variable {C gap : ℝ}

theorem Bounds.all_paths (w : Bounds D H K gap M C)
    (g : Regime D j X σ M U (δ*radius j))
    (tol : Accuracy D σ M C gap δ η) (ha : A ≤ M) (o : ZeroOption) :
    Sh.Upright.Swaps.BoundedPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K A (account D (M*C)) δ η ∧
    Sh.Upright.Swaps.Connections X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K gap (account D (M*C)) δ η ∧
    Sh.Upright.Swaps.LongPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K (account D (M*C)) δ η U := by
  have hM := le_mul_of_one_le_right g.margin.pos.le w.c_one
  have hh := le_mul_of_one_le_left w.cp.le g.margin.one
  have ht := mul_le_of_le_one_left (radius_pos j).le tol.res.one
  exact ⟨bounded_at g.act g.large tol.res g.floor (g.margin.head.trans hM) w.h1
      (w.two.trans hh) (w.km.trans hM) (ha.trans hM) o,
    Bounds.connections w g tol.gap_lt tol.res.one tol.at_ends o,
    g.long ht tol.res g.floor w.h1 w.km
      (mul_le_mul_of_nonneg_left w.span_hi g.margin.pos.le) o⟩

end Accuracy

section Eventual

open Cell (AxisZ Copies RecordZ)
variable {X : AxisZ} {j N m : ℕ} {S : Scales} {V : ℝ → ℝ} {F : Shape}
  {D : Setup} {B₀ J σ L ρ ε M U A H K C Z gap n d e P t T : ℝ}

/-- No upper duration cutoff is needed. The polynomial bound U=n^P
enters just once, for the initial sites of the offered paths. -/
theorem Sustained.eventual (s : Sustained D σ d P)
    (hd : 0 < d) (hm : Margin D M) {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) :
    ∀ᶠ n : ℝ in atTop, ∀ j, n^d ≤ radius j → ∀ X, Active D j X →
      Regime D j X σ M (n^P) (θ*radius j) := by
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop D.L).and ((eventually_ge_atTop (1/θ)).and
      (((tendsto_rpow_atTop s.pos).eventually (eventually_ge_atTop M)).and s.cone)))
  filter_upwards [eventually_ge_atTop (1:ℝ),
    ((tendsto_rpow_atTop hd).const_mul_atTop hθ).eventually (eventually_ge_atTop t₀)]
    with n hn h
  intro j hj X hx
  have hh : t₀ ≤ θ*radius j := le_trans h (mul_le_mul_of_nonneg_left hj hθ.le)
  have hl := (ht₀ _ hh).1
  have hr := mul_le_of_le_one_left (radius_pos j).le h1
  have hL := hl.trans hr
  have big (t : ℝ) (ht : θ*radius j ≤ t) :
      reserve σ M j t ≤ t^(2*σ) ∧ SlowEnough D t (t^(2*σ)) := by
    obtain ⟨_,h₁,h₂,h₃⟩ := ht₀ t (hh.trans ht)
    exact ⟨reserve_small s.toTuning hθ j (D.unit.trans hL) ht h₁ h₂,h₃⟩
  refine ⟨hx,s.toTuning,hm,hL,hl,?_,?_⟩
  · intro t ht
    have ht' := zero_lt_one.trans_le (D.unit.trans (hl.trans ht))
    exact (big t ht).2.smaller
      (hm.pos.le.trans (reserve_lo j s.pos hm.pos.le ht')) (big t ht).1
  · intro t ht
    obtain ⟨he,hs⟩ := big t (hr.trans ht)
    exact ⟨t^(2*σ),he,power_sites s.pos s.power hn (hj.trans ht),hs⟩

end Eventual

end TetrominoDeposition.Shells.Variables.BarSwap
