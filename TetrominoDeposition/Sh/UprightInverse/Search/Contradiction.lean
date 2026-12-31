/-
Le Chen. I9c, strict doubling. Book, Chapter 20. Adapted from SQ1 Q11,
Sh/Duration/Contradiction.lean.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Search.Joint
public import TetrominoDeposition.Sh.UprightInverse.Search.Find
public import TetrominoDeposition.Sh.UprightInverse.Search.GroupPath

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Inverse.Search

open Graphical Cell.PhysicalScaleRatio

lemma conflict {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hN : Clocks P N) {t T : Time}
    {v B δ η A Mp MpP M eps p : ℝ} {k L : ℕ}
    (hB : 0 < B) (he : 0 < eps) (heη : eps ≤ η) (he4 : eps ≤ 1/4)
    (hc : 0 < 1/4 - 2*eps) (hk : 1 ≤ k) (hkδ : MpP + M - k*δ < -M)
    (hA : MpP + M + k*Mp - (1/4-2*eps)*A < -M)
    (hp : 0 < p) (hL : (1-(p/2)^k)^L ≤ 1/10) (hT : gridTime 0 t (L*k) ≤ T)
    (hlocal : p ≤ P.real {ω | endpointBound (N ω) t {y | |(y:ℝ)| ≤ A * B^2}
      (fun x y => (t:ℝ)*v - δ*B - η*|(x:ℝ)-y| / B)})
    (hglobal : 1/2 ≤ P.real {ω | endpointBound (N ω) t univ (fun x y =>
      (t:ℝ)*v + Mp * B + eps * |(y:ℝ)| / (k*B) - |(x:ℝ)-y| / (2*B))})
    (hpre : ∀ s ≤ T, P.real {ω | ¬ ∀ y : ℤ, run (3/4) (N ω) full 0 0 s y - (s:ℝ)*v ≤
      MpP * B + eps * |(y:ℝ)| / B} ≤ 1/10)
    (hend : P.real {ω | ¬ (-(M*B) ≤ run (3/4) (N ω) full 0 0 T 0 - (T:ℝ)*v ∧
      ∀ r : Time, r ≤ T → ∀ (x : ℤ) (q : ℝ), best (3/4) (N ω) full r T x 0 = ↑q →
        q - ((T:ℝ)-r)*v ≤ M*B - |(x:ℝ)|/(4*B))} ≤ 1/5) : False := by
  have hj := endpoint_joint hN t _ _ _ _ hlocal hglobal
  let f := fun (s : Time) (y : ℤ) => MpP * B + eps * |(y:ℝ)| / B + (s:ℝ)*v
  have hf : ∀ s ≤ T, P.real {ω | ¬ ∀ y, run (3/4) (N ω) full 0 0 s y ≤ f s y} ≤ 1/10 := by
    intro s hs
    simpa only [sub_le_iff_le_add, f] using hpre s hs
  obtain ⟨ω,a,hn,⟨hl,hs⟩,ha,hf',hg⟩ := find_batch hN
    ((endpoint_local ..).inter (endpoint_local ..)) hT (half_pos hp) hj hL f hf hend
  refine group_path_false (u := gridTime a t) hn hB he.le heη he4 hc hk hkδ hA
    (fun j _ => gridTime_le t.coe_nonneg (Nat.le_succ j)) ha
    (fun y => sub_le_iff_le_add.mpr (hf' y)) hl (hs _ ha) ?_
  intro j h x y q hq
  obtain ⟨h₁,h₂⟩ := hg j h
  have hq' : best (3/4) (Cell.elapsed (gridTime a t j) (N ω)) full 0 t x y = ↑q := by
    rw [best_after hn]; exact hq
  have hr := Cell.elapsed_good hn (gridTime a t j)
  have one := (endpointEvent_iff hr _ _ _).mp h₁
  have two := (endpointEvent_iff hr _ _ _).mp h₂ y (mem_univ _) x q hq'
  rw [gridTime_succ, NNReal.coe_add, add_sub_cancel_left]
  constructor
  · intro hy
    linarith only [one y hy x q hq']
  · linarith only [two]

end TetrominoDeposition.Sh.Upright.Inverse.Search
