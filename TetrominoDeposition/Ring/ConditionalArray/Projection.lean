/-
Le Chen. Passages on a ring and on its duplicated lift. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalArray.CoverWord
public import TetrominoDeposition.Ring.ConditionalArray.Spread
public import TetrominoDeposition.Ring.Confined.Double
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Passages

open Lift Confined

private lemma representative {L D : ℕ} [NeZero D] (hd : D ≤ 2*L) (x : ZMod D) :
    |((x.val:ℤ):ℝ) - L| ≤ L := by
  rw [Int.cast_natCast]
  have hi : (x.val:ℝ) ≤ 2*(L:ℝ) := by exact_mod_cast x.val_lt.le.trans hd
  exact abs_le.mpr ⟨by linarith only [Nat.cast_nonneg (α:=ℝ) x.val],by linarith only [hi]⟩

private lemma project_weight {D : ℕ} [NeZero D] {U : List (Letter D)}
    {x y : ZMod D} {q : ℤ} {V : Set ℤ} (ht : traceRing U x.val y.val q V) :
    q ∈ weightsAt U y x := by
  obtain ⟨zs,hp,_⟩ := ht
  exact ⟨zs,y.val,hp,by rw [Int.cast_natCast,ZMod.natCast_zmod_val]⟩

variable {L : ℕ} [NeZero L] {W : List (Letter L)} {m E : ℝ}

omit [NeZero L] in
/-- The upper bound needs the same lifted paths but has no condition
on which residue the last lift represents. -/
private lemma project_excess {D : ℕ} [NeZero D] {U : List (Letter D)}
    (hd : D ≤ 2*L) (hf : Fits W) (h : whole W m E) (hE : 0 ≤ E)
    (he : ∀ x y q V, traceRing U x y q V ↔ traceRing W x y q V) :
    excess U m ≤ E := by
  refine excess_le hE ?_
  intro x y q hq
  obtain ⟨zs,z,hp,_⟩ := ((passage_coe_iff U y x q).mp hq).1
  obtain ⟨vs,hv,_⟩ := (he x.val z q (seen x.val zs)).mp ⟨zs,hp,rfl⟩
  have hb : (q:ℝ) ≤ run W 0 ((x.val:ℤ) : ZMod L) := by
    have top : IsGreatest ((fun p : List ℤ × ℤ × ℤ => (p.2.2 : ℝ)) '' Paths W x.val)
        (run W 0 ((x.val:ℤ) : ZMod L)) := by
      simpa only [Pi.zero_apply,zero_add] using paths_top hf 0 x.val
    exact top.2 ⟨(vs,z,q),hv,rfl⟩
  linarith only [hb,(h x.val (representative hd x)).1]

lemma whole.cost_le (h : whole W m E) (hf : Fits W) (hE : 0 ≤ E) :
    cost W m ≤ 2*E := by
  have hd : L ≤ 2*L := Nat.le_mul_of_pos_left _ (by decide)
  have hu : excess W m ≤ E := project_excess hd hf h hE (fun _ _ _ _ => Iff.rfl)
  have hl : deficit W m ≤ E := by
    refine deficit_le hE fun x => ?_
    obtain ⟨q,V,ht,hq⟩ := (h x.val (representative hd x)).2
    exact ⟨q,project_weight (x:=x) (y:=x) ht,hq⟩
  rw [cost,two_mul]
  exact add_le_add hu hl

/-- Select representatives separately at the two widths. Their lower
witnesses prescribe the actual terminal lift as well as the output. -/
lemma whole.pairs (h : whole W m E) (hL : 3 ≤ L) (hf : Fits W)
    (hw : ∀ a ∈ W, isCell a.2) (hE : 0 ≤ E)
    (hl : ∀ x y : ℤ, |(x:ℝ)-L| ≤ L → |(y:ℝ)-L| ≤ L →
      ∃ q V, traceRing W x y q V ∧ m-E ≤ (q:ℝ)) :
    allPairs W m E ∧ allPairs (doubled W) m E := by
  have project {D : ℕ} [NeZero D] (U : List (Letter D)) (hd : D ≤ 2*L)
      (he : ∀ x y q V, traceRing U x y q V ↔ traceRing W x y q V) :
      allPairs U m E := by
    refine allPairs_of_bounds ?_ (project_excess hd hf h hE he)
    intro x y
    obtain ⟨q,V,ht,hq⟩ := hl x.val y.val (representative hd x) (representative hd y)
    exact ⟨q,project_weight (x:=x) (y:=y) ((he _ _ _ V).mpr ht),hq⟩
  exact ⟨project W (Nat.le_mul_of_pos_left _ (by decide)) (fun _ _ _ _ => Iff.rfl),
    project (doubled W) le_rfl (trace_doubled hL W hw)⟩

end TetrominoDeposition.Ring.Passages
