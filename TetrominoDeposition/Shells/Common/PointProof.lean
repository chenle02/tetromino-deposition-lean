/-
Le Chen. Exact support of insertion by a finite list on the two stored halves. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.Change
public import TetrominoDeposition.Shells.Common.PointExt
public import TetrominoDeposition.Shells.Common.PointStep
public import TetrominoDeposition.Shells.Common.PointMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)
open Insertion

private lemma point_prefix_spec {u : ℝ} {X : AxisZ} {f : ℕ → Point} {n : ℕ}
    (hx : RegularAxis X)
    (hd : ∀ i j, i < j → j < n → (f i).1 < (f j).1)
    (hq : ∀ i < n, ∀ w, ¬ Launch X (u+(f i).1) w) :
    RegularAxis (plant u (n,f) X) ∧ ∀ t z, Launch (plant u (n,f) X) t z ↔
      Launch X t z ∨ (t ≠ 0 ∧ ∃ i < n, t = u+(f i).1 ∧ z = (f i).2) := by
  induction n with
  | zero => simpa [plant_zero] using hx
  | succ n ih =>
    obtain ⟨hr,hj⟩ := ih (fun i j hij hj => hd i j hij (Nat.lt_succ_of_lt hj))
      (fun i hi => hq i (Nat.lt_succ_of_lt hi))
    have hs (w : Tag) : ¬ Launch (plant u (n,f) X) (u+(f n).1) w := by
      intro h
      rcases (hj _ _).mp h with hu|⟨_,i,hi,he,_⟩
      · exact hq n (Nat.lt_succ_self n) w hu
      · exact (hd i n hi (Nat.lt_succ_self n)).ne (add_left_cancel he.symm)
    rw [plant_succ]
    obtain ⟨hy,h⟩ := point_step (z := (f n).2) hr hs
    refine ⟨hy,fun t z => ?_⟩
    rw [h,hj]
    constructor
    · rintro ((ho|⟨ht,i,hi,he,hz⟩)|⟨ht,he,hz⟩)
      · exact .inl ho
      · exact .inr ⟨ht,i,Nat.lt_succ_of_lt hi,he,hz⟩
      · exact .inr ⟨ht,n,Nat.lt_succ_self n,he,hz⟩
    · rintro (ho|⟨ht,i,hi,he,hz⟩)
      · exact .inl (.inl ho)
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hi'
      · exact .inr ⟨ht,he,hz⟩
      · exact .inl (.inr ⟨ht,i,hi',he,hz⟩)

lemma plant_spec {u : ℝ} {b : Band} {d : Code} {X : AxisZ} (hx : RegularAxis X)
    (hd : Proper b d) (hq : ∀ t z, Added (u,0) d t z → ∀ w, ¬ Launch X t w) :
    RegularAxis (plant u d X) ∧ ∀ t z, Launch (plant u d X) t z ↔
      Launch X t z ∨ (t ≠ 0 ∧ Added (u,0) d t z) := by
  obtain ⟨n,f⟩ := d
  simp only [point_added]
  exact point_prefix_spec hx hd.2.1 fun i hi =>
    hq _ _ (point_added.mpr ⟨i,hi,rfl,rfl⟩)

end TetrominoDeposition.Shells.Common
