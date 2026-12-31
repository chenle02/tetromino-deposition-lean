/-
Le Chen. One end, in either orientation, on the same option. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.ShortMove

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
      q.cost D.v ≤ (p.restrict l r).cost D.v + η/2 * D.S.B (radius j) := by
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

end TetrominoDeposition.Shells.Variables
