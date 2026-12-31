/-
Le Chen. Use a central visit to localize the comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Regime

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

/-- The paid slack in the one free comparison never exceeds the
second error unit, since these intervals are at least as long as r. -/
lemma Frame.spare (f : Frame D j X T A) (h : radius j ≤ T) :
    D.S.B (radius j) ≤ A^3*D.S.B T :=
  (D.phys.mono (mem_Ioi.mpr (radius_pos _)) (mem_Ioi.mpr f.ht0) h).trans
    (le_mul_of_one_le_left f.hB.le (f.A_one _))

lemma crossing_fits (f : Frame D j X p.duration A)
    (ha : time p.first ≤ 0) (hb : 0 ≤ time p.last) :
    Fits p p.duration (A^D.N*p.duration) := by
  have h := le_mul_of_one_le_left f.ht0.le (f.A_one D.N)
  unfold History.duration at h ⊢
  exact ⟨by linarith,by linarith,le_rfl⟩

lemma Regime.descend (g : Regime D j X σ M U u)
    (G : Core p o l r) (hl : elapsed l r ≤ u) (hu : u ≤ p.duration)
    (hv : ∃ d, p.On o d ∧ d ∈ Icc l r ∧ nearSite (M*D.S.W (radius j)) (p.site d))
    (sl : ∀ t, u ≤ t → s ≤ reserve σ M j t^3*D.S.B t)
    (fit : ∀ a b, Around p o l r a b → u ≤ elapsed a b →
      Fits (p.restrict a b) (elapsed a b) (reserve σ M j (elapsed a b)^D.N*elapsed a b))
    (test : ∀ a b, Around p o l r a b → Comparison X D.v s (p.restrict a b))
    (st : Step D j X o p.duration (reserve σ M j p.duration) p) :
    ∃ a b, Around p o l r a b ∧ u ≤ elapsed a b ∧ elapsed a b ≤ D.J*u ∧
      Reached D j X o p (reserve σ M j) a b := by
  have tr : Track D j X o p l r u s (reserve σ M j) :=
    ⟨G,st.valid,g.pos,hl,fun _ h _ => g.ready h,
      fun _ h _ => g.tune.change _ g.margin.pos.le (g.pos.trans_le h),
      fun _ h _ => sl _ h,
      fun _ _ h ht => g.anchor st.valid hv h ht le_rfl,fit,test⟩
  exact tr.descend hu st

end TetrominoDeposition.Shells.Variables
