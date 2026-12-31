/-
Le Chen. Initial comparison with an ordinary same-site history. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Localize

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

lemma SlowEnough.smaller (h : SlowEnough D T B) (ha : 0 ≤ A) (hab : A ≤ B) :
    SlowEnough D T A :=
  le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab _) (sq_nonneg _)) h

lemma Offered.upper (h : Offered X o D.v (D.S.B (radius j)) p)
    (f : Frame D j X p.duration A) (sm : SlowEnough D p.duration A)
    (fit : Fits p p.duration (A^D.N*p.duration)) (long : radius j ≤ p.duration)
    (hx : nearSite (A^D.N*D.S.W p.duration) p.start) :
    p.cost D.v ≤ 2*(A^3*D.S.B p.duration) := by
  have hp := h.1
  obtain ⟨q,hq,hq'⟩ := f.same_site sm (ordinary_layer hp.1) (ordinary_layer hp.2.1)
    (fit.1.trans (ordinary_time _).ge) ((ordinary_time _).le.trans fit.2.1)
    (by rw [elapsed,ordinary_time,ordinary_time]; rfl) hx
  linarith only [h.2 q hq.1 hq.2.1,hq',f.spare long]

/-- The larger reserve is used only up to G. Beyond that,
the original offer already fits the ordinary comparison at G. -/
lemma Offered.limit (h : Offered X o D.v (D.S.B (radius j)) p)
    (f : Frame D j X p.duration A)
    (fit : Fits p p.duration (A^D.N*p.duration)) (long : radius j ≤ p.duration)
    (hg : A ≤ G) (hx : nearSite (G^D.N) p.start) (sm : SlowEnough D p.duration G)
    (hb : A ≤ B) (bx : Framed D p.duration B o p) : Limited D p.duration B p := by
  let q := f.lift hb
  have hu : p.cost D.v ≤ 2*(B^3*D.S.B p.duration) := by
    rcases le_total B G with h₁|h₁
    · exact h.upper q (sm.smaller q.hA0.le h₁) (f.time_raise fit hb) long (box_first h.1 bx)
    · have q' := f.lift hg
      have h₂ := h.upper q' sm (f.time_raise fit hg) long
        (le_trans hx (le_mul_of_one_le_right (pow_nonneg q'.hA0.le _) f.hW1))
      exact h₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ q'.hA0.le h₁ _) f.hB.le) (by norm_num))
  rw [← mul_assoc] at hu
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ f.hB.le)
  exact (mul_le_mul_of_nonneg_right (by linarith [q.hA8] : 2 ≤ B)
    (pow_nonneg q.hA0.le 3)).trans ((pow_succ' B 3).ge.trans
      (q.A_ex ((by decide : 4 ≤ 8).trans D.k_large)))

lemma Regime.free_step (g : Regime D j X σ M U u) (hr : u ≤ radius j)
    (h : Offered X o D.v (D.S.B (radius j)) p)
    (long : radius j ≤ p.duration) (hx : nearSite U p.start)
    (ha : time p.first ≤ 0) (hb : 0 ≤ time p.last)
    (hv : Anchor p o (M*D.S.W (radius j))) :
    Step D j X o p.duration (reserve σ M j p.duration) p := by
  have f := g.ready (hr.trans long)
  have t := crossing_fits f.toFrame ha hb
  obtain ⟨G,hg,hG,sm⟩ := g.cover _ long
  have v : BaseVisit D p.duration (reserve σ M j p.duration) o p := by
    apply hv.mono
    exact mul_le_mul ((g.above (hr.trans long)).trans (D.caps f.ha).1)
      (D.phys.W_mono (radius_pos j) long) (D.phys.W_pos (radius_pos j)).le
      (zero_le_one.trans (f.A_one _))
  have bx := f.narrow (f.remove_box h.1 t v
    (fun _ => h.limit f.toFrame t long hg (le_trans hx hG) sm))
  have he := h.upper f.toFrame f.small t long (box_first h.1 bx)
  refine ⟨f.toFrame,f.small,f.far,h.1,t,bx,rfl,?_,f.weak_pace t h.1 bx rfl he⟩
  exact he.trans (le_add_of_nonneg_left (mul_nonneg
    (add_nonneg zero_le_one D.tol.le) (D.shape.nonneg _ _ f.ht0.le)))

end TetrominoDeposition.Shells.Variables
