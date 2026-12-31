/-
Le Chen. A final interval for the offered path with a visit near zero. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Central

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

lemma Regime.free_cut (g : Regime D j X σ M U u) (hr : u ≤ radius j)
    (h : Offered X o D.v (D.S.B (radius j)) p)
    (sl : time p.first ≤ 0) (sr : 0 ≤ time p.last)
    (z : Central p o T l r) (ht : radius j ≤ 2*T)
    (hv : ∃ d, p.On o d ∧ d ∈ Icc l r ∧ nearSite (M*D.S.W (radius j)) (p.site d))
    (st : Step D j X o p.duration (reserve σ M j p.duration) p)
    (long : radius j ≤ p.duration) :
    ∃ a b, Around p o l r a b ∧ radius j ≤ elapsed a b ∧ elapsed a b ≤ D.J*(2*T) ∧
      Reached D j X o p (reserve σ M j) a b := by
  rcases le_total p.duration (2*T) with ht'|ht'
  · have le : 2*T ≤ D.J*(2*T) := le_mul_of_one_le_left
      ((radius_pos _).le.trans ht) (by linarith [D.shrink])
    refine ⟨p.first,p.last,z.full h.1,long,ht'.trans le,?_⟩
    rw [Reached,full_cut h.1]
    exact st
  obtain ⟨a,b,ha,h₁,h₂,h₃⟩ :=
    (g.raise (hr.trans ht)).descend (s:=D.S.B (radius j)) z.toCore z.short ht' hv
      (fun _ h' => (g.ready (hr.trans (ht.trans h'))).spare (ht.trans h'))
      (fun _ _ h' hlen => crossing_fits
        (A:=reserve σ M j _) (p:=p.restrict _ _)
        (g.ready (hr.trans (ht.trans hlen))).toFrame (z.crosses h' sl sr).1 (z.crosses h' sl sr).2)
      (fun _ _ h' => h.piece g.act.cut h'.left h'.right (h'.le z.toCore)
        (z.outside h').1 (z.outside h').2) st
  exact ⟨a,b,ha,ht.trans h₁,h₂,h₃⟩

lemma Regime.free_terminal (g : Regime D j X σ M U u) (hr : u ≤ radius j)
    (res : Resolution D R δ η) (big : D.L ≤ δ*radius j)
    (hm : M*G ≤ R) (lo : radius j ≤ T) (hi : T ≤ G*radius j)
    (hv : Anchor p o (M*D.S.W (radius j)))
    (st : Step D j X o T (reserve σ M j T) p) (w : ℝ) :
    Controlled p o D.v w (account D R*D.S.W (radius j)) (account D R*D.S.B (radius j))
      (δ*radius j) (η*D.S.W (radius j)) := by
  have hG : 1 ≤ G := (le_of_mul_le_mul_right (by simpa using lo.trans hi :
    1*radius j ≤ G*radius j) (radius_pos _))
  have cap := (reserve_hi j g.tune.one g.margin.pos.le st.ht0
    (lo.trans (le_mul_of_one_le_left st.ht0.le hG)) hi).trans hm
  have f : Measuring D j X T (reserve σ M j T) R :=
    ⟨st.toFrame,g.large,lo,hi.trans (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left (zero_le_one.trans hG) g.margin.one).trans hm) (radius_pos _).le),cap⟩
  have pr := st.limited st.small st.pace st.length st.eff
  exact f.control res big st.valid st.fit (st.strong st.valid st.fit st.box pr
    (hv.mono (f.near_width (g.above (hr.trans lo))))) pr w

end TetrominoDeposition.Shells.Variables
