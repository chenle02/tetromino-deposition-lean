/-
Le Chen. Iteration and transfer of path bounds to the original history. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Track

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {D : Setup} {X : AxisZ} {o : ZeroOption} {p : History}
  {j : ℕ} {T A B R M h u c : ℝ} {a b d : Layer} {i x y : ℤ}
variable {l r e : Layer} {s t U : ℝ} {F : ℝ → ℝ}

lemma Track.descend (g : Track D j X o p l r u s F)
    (hl : u ≤ p.duration) (st : Step D j X o p.duration (F p.duration) p) :
    ∃ a b, Around p o l r a b ∧ u ≤ elapsed a b ∧ elapsed a b ≤ D.J*u ∧
      Reached D j X o p F a b := by
  have hj : 1 < D.J := by linarith [D.shrink]
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (p.duration/u) hj
  have h (n : ℕ) : ∀ a b, Around p o l r a b → u ≤ elapsed a b →
      Reached D j X o p F a b → elapsed a b ≤ D.J^n*u →
      ∃ d e, Around p o l r d e ∧ u ≤ elapsed d e ∧ elapsed d e ≤ D.J*u ∧
        Reached D j X o p F d e := by
    induction n with
    | zero =>
      intro a b ha hu step ht
      rw [pow_zero,one_mul] at ht
      exact ⟨a,b,ha,hu,ht.trans (le_mul_of_one_le_left g.positive.le hj.le),step⟩
    | succ n ih =>
      intro a b ha hu step ht
      rcases le_total (elapsed a b) (D.J*u) with h'|h'
      · exact ⟨a,b,ha,hu,h',step⟩
      obtain ⟨d,e,he,hu',hlen,step'⟩ := g.next ha step h'
      rw [pow_succ',mul_assoc,← hlen] at ht
      exact ih d e he hu' step' (le_of_mul_le_mul_left ht D.J_pos)
  apply h m _ _ (g.full g.valid) hl _ ((div_lt_iff₀ g.positive).mp hm).le
  rw [Reached,full_cut g.valid]
  exact st

lemma Around.control {C E δ η : ℝ} (h : Around p o l r a b)
    (hp : p.Valid X o) (hc : Cutting X)
    (hg : ∀ d, p.On o d → nearTime T d → d ∈ Icc l r)
    (bound : Controlled (p.restrict a b) o R T C E δ η) :
    Controlled p o R T C E δ η := by
  constructor
  · intro d hd ht
    have h' := h.on hd (hg d hd ht)
    rw [← cut_site hc hp h.left h.right h'.2]
    exact bound.1 d h' ht
  intro d e hd he hde hdt het
  have h1 := h.on hd (hg d hd hdt)
  have h2 := h.on he (hg e he het)
  have h3 := bound.2 d e h1 h2 hde hdt het
  rw [cut_cut hc hp h.left h.right h1.2.1 hde h2.2.2,
    cut_site hc hp h.left h.right h2.2, cut_site hc hp h.left h.right h1.2] at h3
  exact h3

end TetrominoDeposition.Shells.Variables
