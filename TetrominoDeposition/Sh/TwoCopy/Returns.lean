/-
Le Chen. T:sh-order, W1–W3, IV.2 for two copies. Book, Chapter 20. Short returns, and all
path bounds at one radius. Adapted to the square cost from Sh.UprightShellsProofReturns, which
adapts Shells.Variables.{Return, Accuracy}.
-/
module

public import TetrominoDeposition.Sh.TwoCopy.Continuity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.Square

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
    (ha : IsLayer o a) (hb : IsLayer o b) (hta : time a = -(h*radius j))
    (htb : time b = h*radius j) :
    ∃ p, Endpoints X o a b i i p ∧ p.anchorCost D.v ≤ min η 1*D.S.B (radius j) := by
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
    (hc : Controlled p o R (H*radius j) A B ((2*δ)*radius j) (η*D.S.W (radius j)))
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
    Returns X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j)) K h η := by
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
    BoundedPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K A (account D (M*C)) δ η ∧
    Connections X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
      H K gap (account D (M*C)) δ η ∧
    LongPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j))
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

end TetrominoDeposition.Shells.Variables.Square
