/- Le Chen. R1. Positive cuts. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.PositiveCuts.Positions
public import TetrominoDeposition.Shells.Variables.Counting

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {g : ℝ → ℝ} {S : Scales} {ρ ζ : ℝ} {d : Data}

lemma radius_bounds (hr : 0 < ρ) (hρ : ρ < 1/2) {n : ℝ} (hn : 1 ≤ n)
    {j : ℕ} (hj : j ∈ scales ρ n) :
    n^(1-ρ/2) ≤ radius j ∧ radius j ≤ n ∧ n^(1/2 : ℝ) ≤ radius j := by
  have h := (Variables.mem_indices (d := 1-ρ/2) (e := 1-ρ/4) (by linarith)
    (by linarith) hn j).mp hj
  refine ⟨h.1,h.2.trans ?_,le_trans ?_ h.1⟩
  · exact Real.rpow_le_self_of_one_le hn (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

lemma sites (hd : d.Allowed S 4 (1/4)) (hW : 0 ≤ S.W d.n)
    (hb : 4*d.n^d.a*S.W d.n ≤ (d.T : ℝ)^2) :
    ∀ A ∈ ({d.A,d.right} : Set Sources), ∀ i, |(A.site i : ℝ)| ≤ (d.T : ℝ)^2 := by
  have hj : (d.j : ℝ) ∈ Icc 0 (4*d.n^d.a*S.W d.n) := by
    rcases hd.2.2.2.2.1 with h|⟨k,h⟩
    · have hn := hd.1
      rw [h,Int.cast_zero]
      exact ⟨le_rfl,by positivity⟩
    · obtain ⟨h1,_,h2⟩ := hd.2.2.2.2.2 k
      rw [h] at h1 h2
      exact ⟨by exact_mod_cast h1.le,by simpa using h2⟩
  intro A hA i
  have hj' := hj.2.trans hb
  rcases Set.mem_insert_iff.mp hA with rfl|h
  · obtain ⟨h1,_,h2⟩ := hd.2.2.2.2.2 i
    have h3 : (d.A.site i : ℝ) < d.j := by exact_mod_cast h1
    rw [abs_le]
    constructor <;> linarith [hj.1]
  · obtain rfl := Set.mem_singleton_iff.mp h
    change |(d.j : ℝ)| ≤ _
    rwa [abs_of_nonneg hj.1]

lemma contributes_near {n : Counts} {C b : ℝ} (hw : d.WitnessEvent n C b)
    {o : Cut} (ho : d.contributes n o) : |(o.2 : ℝ)| ≤ C*d.T := by
  obtain ⟨_,p,_,⟨_,_,i,_,he,_⟩,_⟩ := (hw.2 o ho).1
  obtain ⟨hl,hu⟩ := spans d.T o.1.toNNReal
  refine (hw.1 _ hl hu).1 _ (Or.inl ?_)
  exact fun hb => (WithBot.bot_lt_coe _).ne (hb.symm.trans he)

end TetrominoDeposition.Sh.Refill
