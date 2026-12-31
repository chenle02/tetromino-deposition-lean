/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.GridHits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {x y z q : ℤ} {J C : Finset ℤ} {s t u r : Time} {m k : ℕ}
variable {Ω : Type*} {N : Ω → Counts} {ω : Ω} {M : ℕ}

lemma grid_of_ahead (hn : regular (N ω)) (h : ahead (N ω) t J C k x u) :
    ∃ δ : Time, 0 < δ ∧ ∀ r : Time, r < δ → ∀ M m : ℕ, m ≤ M →
      tick s r (M-m) ≤ u → t ≤ tick s r M → ω ∈ forwardGrid N s r J C M k x m := by
  induction k generalizing u x with
  | zero => exact ⟨1,zero_lt_one,fun _ _ _ _ _ _ _ => mem_univ _⟩
  | succ k ih =>
    obtain ⟨v,hv,c,hc,hf,j,hj,rest⟩ := h
    obtain ⟨w,hw,tail⟩ := ahead_margin rest
    obtain ⟨δ,hδ,ih'⟩ := ih tail
    refine ⟨min δ (w-v),lt_min hδ (tsub_pos_iff_lt.mpr hw),?_⟩
    intro r hr M m hm hu ht
    have hsu : s ≤ u := le_trans le_self_add hu
    obtain ⟨i,hi,hleft,hright⟩ := locate (hsu.trans_lt hv.1) (hv.2.trans ht)
    have hlo : M-m ≤ i := le_of_not_gt fun hgt =>
      hv.1.not_ge (hright.trans ((tick_mono s r hgt).trans hu))
    have hfar : tick s r (i+1) ≤ w := by
      rw [tick_succ]
      exact le_trans (add_le_add hleft.le (lt_min_iff.mp hr).2.le)
        (add_tsub_cancel_of_le hw.le).le
    let j' := M-(i+1)
    have e : M-j' = i+1 := by unfold j'; omega
    have e' : M-(j'+1) = i := by unfold j'; omega
    simp only [forwardGrid,mem_iUnion,mem_inter_iff,Finset.mem_range]
    refine ⟨j',by unfold j'; omega,c,hc,j,hj,?_,ih' r (lt_min_iff.mp hr).1 M j'
      (Nat.sub_le _ _) (by rwa [e]) ht⟩
    rw [e']
    exact (occupied_iff hn).mpr ⟨v,⟨hleft,hright⟩,hf⟩

theorem ahead_iff_grids (hn : regular (N ω)) (hst : s ≤ t) :
    ahead (N ω) t J C k x s ↔
      ∀ᶠ m in atTop, ω ∈ forwardGrid N s (mesh s t m) J C m k x m := by
  constructor
  · intro h
    obtain ⟨δ,hd,hδ⟩ := grid_of_ahead (s := s) hn h
    filter_upwards [(mesh_small s t).eventually_lt_const hd,
      eventually_gt_atTop (0 : ℕ)] with m hm hm'
    exact hδ _ hm m m le_rfl (by simp) (tick_end hst hm').ge
  · intro he
    obtain ⟨m,hm,hm'⟩ := (he.and (eventually_gt_atTop (0 : ℕ))).exists
    simpa only [tick_end hst hm',Nat.sub_self,tick_zero] using ahead_of_grid hn le_rfl hm

end TetrominoDeposition.Cell
