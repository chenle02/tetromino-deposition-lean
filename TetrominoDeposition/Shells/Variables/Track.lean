/-
Le Chen. A smaller interval enclosing the same layers. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Child

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}

structure Ready (D : Setup) (j : ℕ) (X : AxisZ) (T A : ℝ) : Prop extends Frame D j X T A where
  small : SlowEnough D T A
  far : 2+40*D.F.C*D.J ≤ A
  marginJ : 2^(D.N-1)*D.J ≤ A

/-- Only the central pair of layers must be retained. The lower
duration and the comparison allowance are fixed throughout the descent. -/
structure Track (D : Setup) (j : ℕ) (X : AxisZ) (o : ZeroOption) (p : History)
    (l r : Layer) (u s : ℝ) (F : ℝ → ℝ) : Prop extends Core p o l r where
  valid : p.Valid X o
  positive : 0 < u
  short : elapsed l r ≤ u
  frames : ∀ t, u ≤ t → t ≤ p.duration → Ready D j X t (F t)
  ratio : ∀ t, u ≤ t → D.J*t ≤ p.duration →
    F (D.J*t) ≤ 2*F t ∧ F (D.J*t)^4 ≤ 2*(F t)^4
  slack : ∀ t, u ≤ t → t ≤ p.duration → s ≤ (F t)^3*D.S.B t
  visits : ∀ a b, Around p o l r a b → u ≤ elapsed a b →
    WideVisit D (elapsed a b) (F (elapsed a b)) o (p.restrict a b)
  fits : ∀ a b, Around p o l r a b → u ≤ elapsed a b →
    Fits (p.restrict a b) (elapsed a b) (F (elapsed a b)^D.N*elapsed a b)
  test : ∀ a b, Around p o l r a b → Comparison X D.v s (p.restrict a b)

abbrev Reached (D : Setup) (j : ℕ) (X : AxisZ) (o : ZeroOption) (p : History)
    (F : ℝ → ℝ) (a b : Layer) :=
  Step D j X o (elapsed a b) (F (elapsed a b)) (p.restrict a b)

lemma Around.duration (h : Around p o l r a b) : elapsed a b ≤ p.duration :=
  sub_le_sub (time_mono h.right.2.2) (time_mono h.left.2.1)

namespace Track
variable (g : Track D j X o p l r u s F)
include g

lemma next (h : Around p o l r a b) (st : Reached D j X o p F a b)
    (hu : D.J*u ≤ elapsed a b) :
    ∃ d e, Around p o l r d e ∧ u ≤ elapsed d e ∧ D.J*elapsed d e = elapsed a b ∧
      Reached D j X o p F d e := by
  have h₁ : u ≤ elapsed a b / D.J :=
    (le_div_iff₀ D.J_pos).mpr (by rw [mul_comm]; exact hu)
  have hj : 1 ≤ D.J := by linarith [D.shrink]
  have h₂ := (le_mul_of_one_le_left g.positive.le hj).trans hu
  have h₃ := div_le_self (g.positive.le.trans h₂) hj
  obtain ⟨d,e,h',hd,he,ht⟩ := h.inside g.toCore (g.short.trans h₁) h₃
  have hlen : D.J*elapsed d e = elapsed a b := by rw [ht,mul_div_cancel₀ _ D.J_pos.ne']
  have hmin := h₁.trans_eq ht.symm
  refine ⟨d,e,h',hmin,hlen,?_⟩
  have f := g.frames _ hmin h'.duration
  have hr := g.ratio _ hmin (hlen.le.trans h.duration)
  rw [hlen] at hr
  have hde := h'.le g.toCore
  have h₄ : (p.restrict a b).On o d := ⟨h'.left.1,hd,hde.trans he⟩
  have h₅ : (p.restrict a b).On o e := ⟨h'.right.1,hd.trans hde,he⟩
  have hsub := cut_cut f.cut g.valid h.left h.right hd hde he
  have hfit := g.fits d e h' hmin
  have htest := g.test d e h'
  rw [← hsub] at hfit htest
  have hc := st.child (g.visits a b h h₂) h₄ h₅ hlen f.toFrame hr.1 hr.2 f.marginJ
    f.small f.far hfit htest (g.slack _ hmin h'.duration)
  rw [hsub] at hc
  exact hc

end Track

end TetrominoDeposition.Shells.Variables
