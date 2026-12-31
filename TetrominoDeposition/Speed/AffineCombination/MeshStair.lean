/-
Le Chen. Unit A3 AffineCombination: time-mesh staircase regions on a slab.
Each block has a fixed time interval `Ioc (cuts k) (cuts (k+1))` and integer
box centre `c i k`; `A i` is the union over blocks of `Confined.sites`
rectangles. With separated boxes and nonoverlapping block times the sets
`A i` are pairwise disjoint per tag, and each block's `readAt` field read from
the single `region (A i)` map satisfies `Tracks` on that block. The tuple of
block fields is measurable and independent across `i`.
-/

module

public import TetrominoDeposition.Speed.AffineCombination.TransGeom
public import TetrominoDeposition.Ages.GapConfinedRegion
public import TetrominoDeposition.Ages.GapConfinedRoute
public import TetrominoDeposition.Cell.DisjointRegions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages
open TetrominoDeposition.Ages.Diagram

namespace TetrominoDeposition.Speed
namespace Rays
namespace A3

def meshA {ι : Type} (cuts : ℕ → Time) (dP : Time) (c : ι → ℕ → ℤ) (W : ℝ)
    (N : ℕ) (i : ι) : Tag → Set Time :=
  fun p => ⋃ k : Fin N, Confined.sites (cuts (k : ℕ)) dP (c i (k : ℕ)) W p

lemma mem_meshA {ι : Type} {cuts : ℕ → Time} {dP : Time} {c : ι → ℕ → ℤ}
    {W : ℝ} {N : ℕ} {i : ι} {p : Tag} {x : Time} :
    x ∈ meshA cuts dP c W N i p ↔ ∃ k : Fin N,
      |((p.1 - c i (k : ℕ) : ℤ) : ℝ)| ≤ W ∧
        x ∈ Ioc (cuts (k : ℕ)) (cuts (k : ℕ) + dP) := by
  simp only [meshA, Set.mem_iUnion]
  apply exists_congr
  intro k
  simp only [Confined.sites]
  split <;> simp_all

lemma meshA_disjoint {ι : Type} {cuts : ℕ → Time} {dP : Time}
    (hstep : ∀ k, cuts (k + 1) = cuts k + dP)
    (hdP : 0 < dP) {c : ι → ℕ → ℤ} {W : ℝ} {N : ℕ}
    (hsep : ∀ i j, i ≠ j → ∀ k : Fin N,
      2 * W < |(c i (k : ℕ) : ℝ) - (c j (k : ℕ) : ℝ)|) :
    ∀ p : Tag, Pairwise fun i j => Disjoint (meshA cuts dP c W N i p)
      (meshA cuts dP c W N j p) := by
  have hcs : StrictMono cuts := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [hstep k]
    exact lt_add_of_pos_right _ hdP
  intro p i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  obtain ⟨ki, hboxi, hxki⟩ := mem_meshA.mp hxi
  obtain ⟨kj, hboxj, hxkj⟩ := mem_meshA.mp hxj
  have hkijk : (ki : ℕ) = (kj : ℕ) := by
    by_contra hne
    have hlt : (ki : ℕ) < (kj : ℕ) ∨ (kj : ℕ) < (ki : ℕ) := lt_or_gt_of_ne hne
    rcases hlt with hlt | hlt
    · have hle : cuts ((ki : ℕ) + 1) ≤ cuts (kj : ℕ) :=
        hcs.monotone (by omega)
      have hxi_le : x ≤ cuts ((ki : ℕ) + 1) := by
        rw [hstep (ki : ℕ)]
        exact hxki.2
      have hxkj_lt : cuts (kj : ℕ) < x := hxkj.1
      exact (not_le_of_gt (lt_of_le_of_lt hle hxkj_lt)) hxi_le
    · have hle : cuts ((kj : ℕ) + 1) ≤ cuts (ki : ℕ) :=
        hcs.monotone (by omega)
      have hxj_le : x ≤ cuts ((kj : ℕ) + 1) := by
        rw [hstep (kj : ℕ)]
        exact hxkj.2
      have hxki_lt : cuts (ki : ℕ) < x := hxki.1
      exact (not_le_of_gt (lt_of_le_of_lt hle hxki_lt)) hxj_le
  have hkieq : ki = kj := Fin.ext hkijk
  subst kj
  have hc := hsep i j hij ki
  rw [abs_le] at hboxi hboxj
  have e1 : ((p.1 - c i (ki : ℕ) : ℤ) : ℝ) = (p.1 : ℝ) - (c i (ki : ℕ) : ℝ) := by
    push_cast; ring
  have e2 : ((p.1 - c j (ki : ℕ) : ℤ) : ℝ) = (p.1 : ℝ) - (c j (ki : ℕ) : ℝ) := by
    push_cast; ring
  rw [e1] at hboxi
  rw [e2] at hboxj
  have habs : |(c i (ki : ℕ) : ℝ) - (c j (ki : ℕ) : ℝ)| ≤ 2 * W := by
    rw [abs_le]
    constructor <;> linarith only [hboxi.1, hboxi.2, hboxj.1, hboxj.2]
  linarith only [habs, hc]

def blockObsMap {ι : Type} (cuts : ℕ → Time) (dP : Time) (c : ι → ℕ → ℤ) (N : ℕ) (i : ι)
    (obs : Observation → ℕ) : Fin N → ClockField :=
  fun k r u => obs ((r.1 + c i (k : ℕ), r.2), cuts (k : ℕ),
    cuts (k : ℕ) + min u dP)

lemma blockObsMap_meas {ι : Type} (cuts : ℕ → Time) (dP : Time) (c : ι → ℕ → ℤ) (N : ℕ) (i : ι) :
    Measurable (blockObsMap cuts dP c N i) :=
  Measurable.of_eval fun _k => Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    measurable_pi_apply _

def blockFs {Ω : Type*} [MeasurableSpace Ω] {ι : Type} (X : Diagram Ω)
    (cuts : ℕ → Time) (dP : Time) (c : ι → ℕ → ℤ) (W : ℝ) (N : ℕ) (i : ι)
    (ω : Ω) : Fin N → ClockField :=
  blockObsMap cuts dP c N i (region (meshA cuts dP c W N i) (clocksOf X.N X.B ω))

lemma blockFs_meas {Ω : Type*} [MeasurableSpace Ω] {ι : Type} (X : Diagram Ω)
    (cuts : ℕ → Time) (dP : Time) (c : ι → ℕ → ℤ) (W : ℝ) (N : ℕ) (i : ι) :
    Measurable (blockFs X cuts dP c W N i) :=
  (blockObsMap_meas cuts dP c N i).comp ((region_meas _).comp (clocks_meas X.clocks))

lemma blockFs_indep {Ω : Type*} [MeasurableSpace Ω] {ι : Type} (X : Diagram Ω)
    (cuts : ℕ → Time) (dP : Time) (c : ι → ℕ → ℤ) (W : ℝ) (N : ℕ)
    (hd : ∀ p : Tag, Pairwise fun i j : ι => Disjoint (meshA cuts dP c W N i p)
      (meshA cuts dP c W N j p)) :
    iIndepFun (fun i : ι => blockFs X cuts dP c W N i) X.law := by
  have hind : iIndepFun (fun i : ι =>
      region (meshA cuts dP c W N i) ∘ clocksOf X.N X.B) X.law :=
    regions_independent X.clocks hd
  exact hind.comp (fun i : ι => blockObsMap cuts dP c N i)
    (fun i => blockObsMap_meas cuts dP c N i)

lemma blockFs_tracks {Ω : Type*} [MeasurableSpace Ω] {ι : Type} (X : Diagram Ω)
    (cuts : ℕ → Time) (dP : Time) (c : ι → ℕ → ℤ) (W : ℝ) (N : ℕ) (i : ι)
    (k : Fin N) (ω : Ω) :
    Confined.Tracks (blockFs X cuts dP c W N i ω k) (X.N ω) (X.B ω)
      (cuts (k : ℕ)) dP (c i (k : ℕ)) W := by
  intro y hy e u hu
  have hetag : y + c i (k : ℕ) - c i (k : ℕ) = y := by ring
  have hs : Ioc (cuts (k : ℕ)) (cuts (k : ℕ) + min u dP) ⊆
      meshA cuts dP c W N i (y + c i (k : ℕ), e) := by
    intro v hv
    rw [mem_meshA]
    refine ⟨k, ?_, ⟨hv.1, hv.2.trans (add_le_add (le_refl (cuts (k : ℕ))) (min_le_right _ _))⟩⟩
    rw [show (y + c i (k : ℕ), e).1 = y + c i (k : ℕ) from rfl, hetag]
    exact hy
  have hcond : cuts (k : ℕ) ≤ cuts (k : ℕ) + min u dP ∧
      Ioc (cuts (k : ℕ)) (cuts (k : ℕ) + min u dP) ⊆
        meshA cuts dP c W N i (y + c i (k : ℕ), e) := ⟨le_self_add, hs⟩
  simp only [blockFs, blockObsMap, region, ite_eq_left hcond, clocksOf, fieldOf,
    elapsed, min_eq_left hu]

end A3
end Rays
end TetrominoDeposition.Speed
