/- Le Chen. Pathwise cost at a winner and the adjacent contact. -/
module

public import TetrominoDeposition.Sh.Spatial.Vacancy.Paths

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.AnchorMoment.Hole

open Graphical
open Sh.Vacancy (Rows BoundedRows Sorted combined label dest hat launch live last first base
  generator true_iff false_iff)
variable {D : Rows} {b : ℝ} {z i : ℤ}


lemma charge_le (h : BoundedRows D) (b : ℝ) (f : ℤ → ℝ) (z i : ℤ) :
    charge (update (board D b) z) f i ≤ ↑(inserted (update (board D b) z) f) := by
  let E : Rows := { D with H := fun j => ↑(f (j+1)) }
  have he : BoundedRows E := ⟨h.finA,h.finB,h.reached,fun j => by simp [E]⟩
  have eq : shifted E = f := by ext; simp [shifted,E]
  have r := repr (he.up z) b
  rw [board_up] at r
  change inserted (update (board E b) z) (shifted E) = first E b z at r
  rw [eq] at r
  have e := (first_le he b _ z).mp r.ge i
  rw [eq] at e
  exact e

lemma real_joint {p : ℤ → Pair} {f : ℤ → ℝ} {M : ℝ}
    (hi : joint (p i) + ↑(f i) = ↑M) : joint (p i) = ↑(M - f i) := by
  cases e : joint (p i) <;> simp [e,← WithBot.coe_add] at hi ⊢
  linarith

lemma lower {p : ℤ → Pair} {f : ℤ → ℝ} {M : ℝ}
    (hi : joint (p i) + ↑(f i) = ↑M)
    (hc : ∀ z, charge (update p z) f i ≤ ↑(inserted (update p z) f)) (z : ℤ) :
    M - roughness p f i ≤ inserted (update p z) f := by
  have hu := joint_up p z i
  rw [real_joint hi] at hu
  have hh := (add_le_add_left hu (↑(f (imageSite (update p z) i)) : Score)).trans (hc z)
  rw [← WithBot.coe_add,WithBot.coe_le_coe] at hh
  have he : |f (i+1) - f i| ≤ roughness p f i - 1 := by
    unfold roughness
    simp only [add_sub_cancel_left]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  rw [abs_le] at he
  unfold imageSite at hh
  split at hh <;> linarith

lemma local_estimate {p : ℤ → Pair} {f : ℤ → ℝ} {M : ℝ}
    (hi : joint (p i) + ↑(f i) = ↑M)
    (hc : ∀ z, charge (update p z) f i ≤ ↑(inserted (update p z) f))
    (hm : ∀ j, joint (p j) + ↑(f j) ≤ (↑M : Score)) :
    let k := cut p
    let Y := roughness p f i
    gainAt p f ≤ 6*Y ∧ (0 < gainAt p f → edge p k ∧
      (↑M : Score) ≤ joint (p k) + ↑(f k) + ↑(4*Y) ∧
      (↑M : Score) ≤ joint (p (k+1)) + ↑(f (k+1)) + ↑(4*Y)) := by
  let k := cut p
  let Y := roughness p f i
  have hb : max |f (k+1)-f k| |f (k+2)-f (k+1)| ≤ Y-1 := by
    dsimp only [Y,roughness,k]
    rw [add_sub_cancel_left,show cut p + 2 = cut p + 1 + 1 by omega]
    exact le_max_right _ _
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hb
  have hy := (abs_nonneg _).trans h₁
  rw [abs_le] at h₁ h₂
  dsimp only
  unfold gainAt
  dsimp only
  split
  next he =>
    have e : edge p k := he
    obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt
      ((bot_lt_iff_ne_bot.mpr e.1.1).trans_le (show _ ≤ joint (p k) from le_max_left _ _)))
    obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt
      ((bot_le.trans_lt e.2).trans_le (show _ ≤ joint (p (k+1)) from le_max_right _ _)))
    have ha := hm k
    have hd := hm (k+1)
    rw [← hu,← WithBot.coe_add,WithBot.coe_le_coe] at ha
    rw [← hv,← WithBot.coe_add,WithBot.coe_le_coe] at hd
    let L := min (u+1) v + f (if v ≤ u+1 then k+2 else k+1) - inserted (update p k) f
    let R := min u (v+1) + f (if u < v+1 then k else k+1) - inserted (update p (k+1)) f
    have hl := lower hi hc k
    have hr := lower hi hc (k+1)
    have a : L ≤ v+f (k+1)-M+3*Y := by
      unfold L; split <;> linarith [min_le_right (u+1) v]
    have b : L ≤ u+f k-M+3*Y := by
      unfold L; split <;> linarith [min_le_left (u+1) v]
    have c : R ≤ v+f (k+1)-M+3*Y := by
      unfold R; split <;> linarith [min_le_right u (v+1)]
    have d : R ≤ u+f k-M+3*Y := by
      unfold R; split <;> linarith [min_le_left u (v+1)]
    unfold k at hu hv
    simp only [← hu,← hv,WithBot.unbotD_coe,← WithBot.coe_add,WithBot.coe_le_coe]
    change max L 0 + max R 0 ≤ 6*Y ∧
      (0 < max L 0 + max R 0 → _ ∧ M ≤ u + f k + 4*Y ∧ M ≤ v + f (k+1) + 4*Y)
    constructor
    · have l : max L 0 ≤ 3*Y := max_le (by linarith) (by linarith)
      have r : max R 0 ≤ 3*Y := max_le (by linarith) (by linarith)
      linarith
    intro hg
    have pos : 0 < L ∨ 0 < R := by
      by_contra! h
      simp [h.1,h.2] at hg
    refine ⟨e,?_⟩
    rcases pos with h|h <;> constructor <;> linarith
  next => exact ⟨show 0 ≤ 6*Y by linarith,fun h => (lt_irrefl _ h).elim⟩

theorem pathwise (hp : AnchorPaths) (x : Counts) (hx : good x) (t s : Time)
    (h : s ≤ t) (n : ℕ) (a i : ℤ) (hi : total x t s n a i = ↑(optimum x t n a)) :
    let p := arrival x t s n a
    let f := AnchorTest.free x s
    let Y := roughness p f i
    gainAt p f ≤ 6 * Y ∧ (0 < gainAt p f → contact x t s n a (4*Y)) := by
  have hc (z : ℤ) := charge_le (bounded hx h n) a (AnchorTest.free x s) z i
  simp only [read_board hp hx h] at hc
  have hm := total_le hp hx h n a
  have he := local_estimate (p := arrival x t s n a) (f := AnchorTest.free x s)
    (M := optimum x t n a) (i := i) hi hc hm
  refine ⟨he.1,fun hg => ?_⟩
  obtain ⟨e,L,R⟩ := he.2 hg
  exact ⟨_,.inl ⟨e.1.1,e.1.2,e.2⟩,fun j => ⟨(hm j).trans L,(hm j).trans R⟩⟩

end TetrominoDeposition.Sh.AnchorMoment.Hole
