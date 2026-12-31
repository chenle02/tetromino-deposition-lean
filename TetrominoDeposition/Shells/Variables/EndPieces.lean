/-
Le Chen. Two ordered short subpaths of a minimizing path. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Least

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

lemma fits_radius (f : Regime D j X σ M U u) (hh : H ≤ M)
    (ha : nearTime (H*radius j) a) (hb : nearTime (H*radius j) b)
    (ht : u ≤ elapsed a b) :
    -(reserve σ M j (elapsed a b)^D.N*elapsed a b) ≤ time a ∧
      time b ≤ reserve σ M j (elapsed a b)^D.N*elapsed a b := by
  have h := f.span ht hh
  exact ⟨(neg_le_neg h).trans (abs_le.mp ha).1,(abs_le.mp hb).2.trans h⟩

lemma inner_time (ha : nearTime T p.first) (hb : nearTime T p.last)
    (hd : p.On o d) : nearTime T d :=
  abs_le.mpr ⟨(abs_le.mp ha).1.trans (time_mono hd.2.1),
    (time_mono hd.2.2).trans (abs_le.mp hb).2⟩

lemma Regime.focus (g : Regime D j X σ M U u)
    (hh : H ≤ M) (ha : nearTime (H*radius j) p.first) (hb : nearTime (H*radius j) p.last)
    (h : Optimal X o D.v p)
    (st : Step D j X o p.duration (reserve σ M j p.duration) p)
    (hd : p.On o d) (hx : nearSite (M*D.S.W (radius j)) (p.site d))
    (ht : u ≤ t) (ht' : t ≤ p.duration) :
    ∃ a b, Around p o d d a b ∧ t ≤ elapsed a b ∧ elapsed a b ≤ D.J*t ∧
      Reached D j X o p (reserve σ M j) a b := by
  have ht0 := g.pos.le.trans ht
  apply (g.raise ht).descend (s:=0) ⟨hd,hd,le_rfl⟩ (by simpa [elapsed] using ht0) ht'
    ⟨d,hd,⟨le_rfl,le_rfl⟩,hx⟩ _ _ _ st
  · intro t' h'
    have f := g.ready (ht.trans h')
    exact mul_nonneg (pow_nonneg f.hA0.le _) f.hB.le
  · intro a b e h'
    obtain ⟨hl,hr⟩ := fits_radius g hh (inner_time ha hb e.left)
      (inner_time ha hb e.right) (ht.trans h')
    exact ⟨hl,hr,le_rfl⟩
  · intro a b e
    exact h.piece g.act.cut st.valid e.left e.right (e.lo.trans e.hi)

def EndPiece (D : Setup) (j : ℕ) (X : AxisZ) (o : ZeroOption) (σ M u : ℝ)
    (p : History) (a b : Layer) :=
  2*u ≤ elapsed a b ∧ elapsed a b ≤ D.J*(2*u) ∧ Reached D j X o p (reserve σ M j) a b

lemma Bounds.ends (w : Bounds D H K gap M C) (g : Regime D j X σ M U u)
    (floor : 2*(D.J*(2*u)) < gap*radius j)
    (hp : p.Valid X o) (pair : PairAt D j o H K gap p.first p.last p.start p.finish)
    (h : Optimal X o D.v p) :
    ∃ a b, p.On o a ∧ p.On o b ∧ a ≤ b ∧
      EndPiece D j X o σ M u p p.first a ∧ EndPiece D j X o σ M u p b p.last := by
  obtain ⟨_,_,ha,hb,hl,hx,hy⟩ := id pair
  have hu := g.pos
  have h₁ : 2*u ≤ gap*radius j := by
    linarith only [floor,hu,mul_le_mul_of_nonneg_right D.shrink hu.le]
  have h₂ : u ≤ 2*u := by linarith only [hu]
  have st := (w.block g (h₂.trans h₁) pair).step hp rfl rfl rfl rfl h
  have hv := mul_le_mul_of_nonneg_right w.km (D.phys.W_pos (radius_pos j)).le
  obtain ⟨a₀,a,hla,ua,va,sa⟩ := g.focus w.hm ha hb h st (on_first hp)
    (by rw [at_first hp]; exact le_trans hx hv) h₂ (h₁.trans hl)
  obtain ⟨b,b₀,hlb,ub,vb,sb⟩ := g.focus w.hm ha hb h st (on_last hp) (le_trans hy hv)
    h₂ (h₁.trans hl)
  have h₃ := le_antisymm hla.lo hla.left.2.1
  have h₄ := le_antisymm hlb.right.2.2 hlb.hi
  subst a₀ b₀
  refine ⟨a,b,hla.right,hlb.left,(earlier ?_).le,⟨ua,va,sa⟩,⟨ub,vb,sb⟩⟩
  unfold elapsed at va vb
  linarith only [va,vb,hl,floor]

end TetrominoDeposition.Shells.Variables
