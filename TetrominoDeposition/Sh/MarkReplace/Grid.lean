/-
Le Chen. P:sh-chord A3, Chapter 20. An attained path splits along the regular grid. Recover
the two outer crossings and their exact pay after removing a specified piece. Adapted from
Cell/GridWitness, GridSection and GridEnds.
-/
module

public import TetrominoDeposition.Sh.MarkReplace.Cross
public import TetrominoDeposition.Cell.GridWitness

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link.MarkReplace

open Graphical Cell
open Cell.Chord (piecePay gridPaySum gridTime grid_succ pay_add optimalPieces)

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : Cell.Chord.TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y o κ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

def followsGrid (f : Film) (s : Time) (j : ℕ) (X Y : ℕ → ℤ) :=
  ∀ i < j, Y i ∈ weightsAt (frames f) f.val.2 (gridTime s i) (gridTime s (i+1))
    (X i) (X (i+1))

lemma grid_witness (hk : k ∈ weightsAt (frames f) f.val.2 0 (gridTime s j) x y) (w : ℝ) :
    ∃ X Y, X j = y ∧ followsGrid f s j X Y ∧ gridPaySum w X Y j = piecePay w x y k := by
  induction j generalizing y k with
  | zero =>
    obtain ⟨cs,h⟩ := hk
    have he : gridTime s 0 = 0 := by simp [gridTime]
    rw [he] at h
    cases h with
    | stop => exact ⟨fun _ => x,fun _ => 0,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim,
        by simp [gridPaySum,piecePay]⟩
    | step hu => exact ((not_lt.mpr hu.2) hu.1).elim
  | succ m ih =>
    obtain ⟨cs,h⟩ := hk
    have ht : gridTime s m ≤ gridTime s (m+1) := by rw [grid_succ]; exact le_self_add
    obtain ⟨z,l,r,a,b,hb,ha,_,rfl⟩ := cut_route bot_le ht h
    obtain ⟨X,Y,hX,hY,hZ⟩ := ih (y:=z) (k:=a) ⟨r,ha⟩
    let U := fun i => if i ≤ m then X i else y
    let V := fun i => if i < m then Y i else b
    refine ⟨U,V,by simp [U],?_,?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
      · simpa only [U,V,ite_eq_left h',ite_eq_left h'.le,ite_eq_left (Nat.succ_le_of_lt h')] using hY i h'
      subst i
      simpa [U,V,hX] using (show b ∈ weightsAt (frames f) f.val.2 (gridTime s m)
        (gridTime s (m+1)) z y from ⟨l,hb⟩)
    have he : gridPaySum w U V m = gridPaySum w X Y m := by
      apply Finset.sum_congr rfl
      intro i hi
      have h' := Finset.mem_range.mp hi
      simp only [U,V,ite_eq_left h',ite_eq_left h'.le,ite_eq_left (Nat.succ_le_of_lt h')]
    rw [pay_add w x z,← hZ,← he]
    simp [gridPaySum,Finset.sum_range_succ,U,V,hX]

variable {X₁ Y₁ : ℕ → ℤ}

lemma grid_attained (hf : readyFilm f) (s : Time) (j : ℕ) (w : ℝ) :
    ∃ X Y, optimalPieces (frames f) f.val.2 w (gridTime s j) s j X Y := by
  let T := gridTime s j
  obtain ⟨x,hx⟩ := cross_start hf T w
  obtain ⟨q,hq,hp⟩ := (cross_early hf).mp hx
  obtain ⟨k,hk,cs,h⟩ := optimal_weight (s:=0) hf.1 bot_le
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hq))
  rw [hk,WithBot.coe_le_coe] at hq
  have he : piecePay w x 0 k ≤ filmScore T w f :=
    cross_score hf ((cross_early hf).mpr ⟨k,hk.ge,rfl⟩)
  have hl : filmScore T w f ≤ piecePay w x 0 k := by
    rw [hp]
    exact add_le_add_left (Int.cast_le.mpr hq) _
  obtain ⟨X,Y,hX,hY,hZ⟩ := grid_witness (f:=f) (s:=s) (j:=j)
    (x:=x) (y:=0) (k:=k) ⟨cs,h⟩ w
  exact ⟨X,Y,hX,hY,hZ.trans (he.antisymm hl)⟩

lemma grid_section (hf : readyFilm f) (h : followsGrid f s j X₁ Y₁) (w : ℝ)
    {m : ℕ} (hi : i ≤ m) (hj : m ≤ j) :
    leg (frames f) f.val.2 (gridTime s i) (gridTime s m) (X₁ i) (X₁ m) w
      (gridPaySum w X₁ Y₁ m-gridPaySum w X₁ Y₁ i) := by
  induction m, hi using Nat.le_induction with
  | base => rw [sub_self]; exact leg.stay hf.1 le_rfl
  | succ m hm ih =>
    have ht : gridTime s i ≤ gridTime s m := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hm) (show 0 ≤ s from bot_le)
    have hu : gridTime s m ≤ gridTime s (m+1) := by rw [grid_succ]; exact le_self_add
    have he : gridPaySum w X₁ Y₁ (m+1)-gridPaySum w X₁ Y₁ i =
        gridPaySum w X₁ Y₁ m-gridPaySum w X₁ Y₁ i+
          piecePay w (X₁ m) (X₁ (m+1)) (Y₁ m) := by
      rw [gridPaySum,Finset.sum_range_succ]
      unfold gridPaySum
      ring
    rw [he]
    exact leg.join hf.1 ht hu (ih (by omega))
      ⟨Y₁ m,best_weight hf.1 hu (h m hj),rfl⟩

lemma end_sections {X₁ Y₁ : ℕ → ℤ} (hf : readyFilm f) (hi : i < j)
    (h : optimalPieces (frames f) f.val.2 w (gridTime s j) s j X₁ Y₁)
    (ht : t = gridTime s i) (hl : t+s+l = gridTime s j) :
    ∃ p r, crossed (early t f) t (X₁ 0) (X₁ i) w p ∧
      crossed (excerpt (t+s) l f) l (X₁ (i+1)) 0 w r ∧
      filmScore (gridTime s j) w f = p + piecePay w (X₁ i) (X₁ (i+1)) (Y₁ i) + r := by
  have hg : followsGrid f s j X₁ Y₁ := h.2.1
  let F := gridPaySum w X₁ Y₁
  refine ⟨F i,F j-F (i+1),?_,?_,?_⟩
  · rw [cross_early hf,ht]
    have he := grid_section hf hg w (Nat.zero_le i) hi.le
    simpa [gridTime,gridPaySum,F] using he
  · rw [cross_iff hf,hl,ht,← grid_succ]
    have he := grid_section hf hg w (Nat.succ_le_of_lt hi) le_rfl
    rw [h.1] at he
    exact he
  have he : F j = filmScore (gridTime s j) w f := h.2.2
  have he' : F (i+1) = F i+piecePay w (X₁ i) (X₁ (i+1)) (Y₁ i) := Finset.sum_range_succ _ _
  rw [← he,he']
  ring

end TetrominoDeposition.Sh.Link.MarkReplace
