/-
Le Chen. Square V.3 Chapter 20. Adapted from Shells.ForceEvent.total. Each closed test
dominates the pre-to-pre cost test since the omitted last instant has zero time.
-/
module

public import TetrominoDeposition.Sh.PanelBands.Trials
public import TetrominoDeposition.Shells.Interior.CylConfined

@[expose] public section
noncomputable section

open Set
namespace TetrominoDeposition.Sh.PanelBands

open Shells
open Cell (AxisZ)
open SlabCost (cost)
open Cuts.Parts.Supply.Free (instant_pay split_pay three_pay middle_pay)

private lemma empty_cost (p : History) (c : Layer) (v : ℝ) :
    cost v (p.restrict c c) = 0 := by
  simp [cost,History.duration,Anchor.pay,History.restrict]

lemma total {a v s L : ℝ} {m : ℕ} {J : Set ℤ} {X : AxisZ} {p : History}
    (hs : 0 ≤ s) (hp : p.Across X none (before a) (after (a+m*s)))
    (hc : p.Confined none J) (h : ∀ j : ℕ, j < m → ∀ q,
      ¬ BoxCrossing v (a+j*s) (a+j*s+s) L J X q) :
    m*L - 2 ≤ cost v p := by
  have cut := CuttingPlanarity.cutting X
  have on (j : ℕ) (hj : j ≤ m) : p.On none (before (a+j*s)) := by
    have h1 : (j:ℝ)*s ≤ m*s := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hs
    have h2 : 0 ≤ (j:ℝ)*s := by positivity
    refine ⟨.inl rfl,?_,?_⟩
    · rw [hp.2.1]
      exact Selected.before_mono (le_add_of_nonneg_right h2)
    · rw [hp.2.2]
      exact Prod.Lex.toLex_mono (Prod.mk_le_mk.mpr ⟨by linarith,Fin.zero_le _⟩)
  have key (j : ℕ) (hj : j ≤ m) : j*L ≤ cost v (p.restrict p.first (before (a+j*s))) := by
    induction j with
    | zero =>
      have : before (a+(0:ℕ)*s) = p.first := by rw [hp.2.1]; simp
      rw [this,empty_cost]; simp
    | succ j ih =>
      have hj' : j < m := hj
      have h1 := on j hj'.le
      have h2 := on (j+1) hj
      have he : a+((j+1:ℕ):ℝ)*s = a+j*s+s := by push_cast; ring
      rw [he] at h2 ⊢
      have hle : before (a+j*s) ≤ before (a+j*s+s) := Selected.before_mono (le_add_of_nonneg_right hs)
      have e1 := three_pay cut hp.1 h1 h2 hle v
      have e2 := split_pay cut hp.1 h2 v
      have h3 : L ≤ cost v (p.restrict (before (a+j*s)) (before (a+j*s+s))) := by
        have hpost : p.On none (after (a+j*s+s)) := by
          refine ⟨.inr (.inl rfl),h2.2.1.trans (Diameter.splice_before_lt_after _).le,?_⟩
          rw [hp.2.2,← he]
          exact Selected.after_mono (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hs))
        have hba := (Diameter.splice_before_lt_after (a+j*s+s)).le
        have h4 := middle_pay cut hp.1 h1 h2 hpost hle hba v
        have hi : cost v (p.restrict (before (a+j*s+s)) (after (a+j*s+s))) ≤ 0 := by
          change v * ((a+j*s+s)-(a+j*s+s)) - _ ≤ _
          rw [sub_self,mul_zero]
          exact sub_nonpos.mpr (Nat.cast_nonneg _)
        have hi' : L < cost v (p.restrict (before (a+j*s)) (after (a+j*s+s))) := by
          apply lt_of_not_ge
          intro hh
          exact h j hj' _ ⟨⟨(Variables.cut_endpoints cut hp.1 h1 hpost (hle.trans hba)).1,hh⟩,
            Interior.cyl_restrict cut hp.1 hc h1.1 hpost.1 ⟨h1.2.1,hle.trans hba,hpost.2.2⟩⟩
        linarith only [hi',hi,h4]
      have := ih hj'.le
      push_cast at *
      linarith only [e1,e2,h3,this]
  have hm := on m le_rfl
  have e := split_pay cut hp.1 hm v
  have hv := (Variables.cut_endpoints cut hp.1 hm (Variables.on_last hp.1) hm.2.2).1
  have hi := (instant_pay hv.1 (by rw [hv.2.1,hv.2.2,hp.2.2]; rfl) v).2
  linarith only [e,key m le_rfl,(abs_le.mp hi).1]

end TetrominoDeposition.Sh.PanelBands
