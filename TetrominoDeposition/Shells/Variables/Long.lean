/-
Le Chen. Conclusion 3 under explicit scale requirements. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.FreeCut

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

theorem Regime.long (g : Regime D j X σ M U u) (hr : u ≤ radius j)
    (res : Resolution D R δ η) (big : D.L ≤ δ*radius j)
    (hh : 1 ≤ H) (hk : K ≤ M) (hm : M*(D.J*(2*H)) ≤ R) (o : ZeroOption) :
    LongPaths X o D.v (radius j) (D.S.W (radius j)) (D.S.B (radius j)) H K
      (account D R) δ η U := by
  intro m site offer sites p long _ sl sr he visit
  obtain ⟨h,hx⟩ := he.offered D.v sites
  obtain ⟨d,hd,hdt,hds⟩ := visit
  have ht0 := (radius_pos j).trans_le (le_mul_of_one_le_left (radius_pos _).le hh)
  obtain ⟨l,r,z⟩ := central_exists h.1 ht0 hd hdt
  have hv : nearSite (M*D.S.W (radius j)) (p.site d) := le_trans hds
    (mul_le_mul_of_nonneg_right hk (D.phys.W_pos (radius_pos _)).le)
  have st := g.free_step hr h long hx sl sr ⟨d,hd,hv⟩
  have hi := z.keep d hd hdt
  have hu := (le_mul_of_one_le_left (radius_pos j).le hh).trans
    (le_mul_of_one_le_left ht0.le (by norm_num : (1:ℝ) ≤ 2))
  obtain ⟨a,b,ar,lo,hb,hf⟩ := g.free_cut hr h sl sr z hu ⟨d,hd,hi,hv⟩ st long
  apply ar.control h.1 g.act.cut z.keep
  rw [← mul_assoc (2:ℝ) H,← mul_assoc D.J] at hb
  apply g.free_terminal hr res big hm lo hb _ hf
  have hd' := ar.on hd hi
  refine ⟨d,hd',?_⟩
  rw [cut_site g.act.cut h.1 ar.left ar.right hd'.2]
  exact hv

end TetrominoDeposition.Shells.Variables
