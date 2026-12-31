/- Le Chen. J3-C. J2 on decreasing dyadic levels, one candidate per retained slot. -/
module

public import TetrominoDeposition.Sh.Swap.Selection.Law
public import TetrominoDeposition.Sh.Swap.Selection.Slots
public import TetrominoDeposition.Sh.Swap.Selection.Changes

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Supply

open Ordered

variable {t : Trial} {A : Type} [MeasurableSpace A] {κ : Measure A}
  {c : Changes A} {p C err : ℝ} {b : ℕ} {g : ℝ → ℝ}

abbrev size (t : Trial) := dyadicCount t.n t.B.ρ

def grid (t : Trial) (κ : Measure A) (c : Changes A) (p : ℝ) (b : ℕ)
    {J : ℕ} (idx : Fin J → Fin b → Fin (size t)) :
    Blocks Pairs (Clock × Clock) J b where
  atRadius j k := t.patch (Radii.level t.B.ρ t.n (idx j k))
  trial j k := t.attempt κ c p b (Radii.level t.B.ρ t.n (idx j k))

/-- Changes act at a smaller radius than all the candidates in earlier
blocks. Their successes and their attempt indicators are preserved. -/
lemma make_blocks [IsProbabilityMeasure κ] (hM : t.M.Law) (hg : t.B.Geometry)
    (hp : t.B.S.Physical g) (hu : t.B.ShellInput t.M) (hl : 1 ≤ t.L)
    (hr : Regular t) (hz : t.volume univ ≠ 0)
    (hb : 0 < b) (hsep : 2 / (2:ℝ)^b ≤ t.B.h) (hsize : 10*b ≤ size t)
    (hpos : 0 < p) (hc : ChangesAt t.B t.M t.n κ c C)
    (hd : ∀ o ∈ t.region ×ˢ t.region, ∀ j ∈ t.indices,
      ((t.M.fixed o).prod κ).map (uncurry (t.change c j)) ≤ ENNReal.ofReal C • t.M.fixed o)
    (ht : t.Creates κ c p b err) :
    ∃ (B : Blocks Pairs (Clock × Clock) (size t / (2*b)) b) (U : Set Pairs),
      t.mass Uᶜ ≤ ENNReal.ofReal err ∧
      BlockLaws t.law t.M.fresh t.weights B U (C / (p/2)) := by
  have hμ := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Space.fresh; infer_instance
  obtain ⟨G,op,laws⟩ := hM.2.2.2.2 t.T
  have hfix := Trial.fixed hM hg hl hu.1 op (joint_preserves hM hr.1 hz laws)
  obtain ⟨_,_,idx,_,hs,hin⟩ := slots hb hsize
  let J := size t / (2*b)
  let jx := fun (i : Fin J) (a : Fin b) => Radii.level t.B.ρ t.n (idx i a)
  have hj (i : Fin J) (a : Fin b) : jx i a ∈ t.indices := Radii.level_mem (ρ := t.B.ρ) (n := t.n) (idx i a)
  let B := grid t κ c p b idx
  obtain ⟨hm,U,hU,herr,hx⟩ := ht
  have hf (i : Fin J) (a : Fin b) : FixedLaws t.law t.M.fresh t.weights (B.atRadius i a) :=
    hfix (jx i a)
  have ha (i : Fin J) (a : Fin b) : MeasurableSet (B.trial i a) := hm _ (hj i a)
  have gap (i j : Fin J) (hij : i < j) (a k : Fin b) : jx j k + b ≤ jx i a :=
    Radii.level_gap (ρ := t.B.ρ) (n := t.n) (i := idx i a) (j := idx j k) (hs i j hij a k)
  refine ⟨B,U,herr,hf,?_,ha,hU,?_,?_⟩
  · intro i j hij a k
    have hi : 1 ≤ t.B.h * (2:ℝ)^b :=
      (by norm_num : (1:ℝ) ≤ 2).trans ((div_le_iff₀ (by positivity)).mp hsep)
    have hle : t.B.box (jx j k) ≤ t.B.hole (jx i a) :=
      Radii.holes_nested (D := t.B.D) (ρ := t.B.ρ) (n := t.n) (i := idx i a) (j := idx j k)
        hp (by linarith [hg.1]) hi (hs i j hij a k)
    exact ⟨fun x f => op.inside _ _ hle x f,
      Trial.inner_swap hg hu.1 op ((Nat.le_add_right _ _).trans (gap i j hij a k))⟩
  · intro x h
    exact retained (ρ := t.B.ρ) (n := t.n) (t.attempt κ c p b) x idx hin
      (slot_count hb hsize) (hx x h).1
  · intro j k
    obtain ⟨pts,H⟩ := (hc _ (hj j k)).1
    have hm' : Measurable (uncurry (t.change c (jx j k))) :=
      Radii.moved_meas (Radii.lens_meas (A := t.T) t.M.translates hM.2.2.2.1)
        (Radii.back_meas (A := t.T) t.M.translates hM.2.2.2.1) H.meas
    refine change_pair hf ha hU (half_pos hpos) hr.2.2.1 hm'
      (integrate_cuts hM hr.1 hm' fun o ho => hd o ho _ (hj j k)) ?_
    rintro x ⟨h,h'⟩
    obtain ⟨Y,hY,hy,hout⟩ := (hx x h).2 _ (hj j k) h'
    refine ⟨Y,hY,hy,fun y hmem => ?_⟩
    obtain ⟨hyes,heq,hearlier⟩ := hout y hmem
    refine ⟨heq,hyes,fun i hij a => ?_⟩
    have hprev := hearlier _ (hj i a) (gap i j hij a k)
    exact ⟨hprev.1.symm,hprev.2.symm⟩

end Supply

end TetrominoDeposition.Sh.Swap
