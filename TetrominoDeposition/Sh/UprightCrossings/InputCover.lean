/-
Le Chen. T:sh-order, I13e–g. D1. All systems, runs and centres before any choice of
boxes. Book, Chapter 20. Adapts Sh.AnchorCrossings.InputCover.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.OldTests
public import TetrominoDeposition.Sh.UprightCrossings.CoreData
public import TetrominoDeposition.Sh.UprightCrossings.Analytic

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree Allowed)

open Variables (Scales)
open Diameter (Region)
open Filter
open scoped ENNReal
open Lines (Change Coupled)
namespace Panels

variable {p : Panels} {ι V : Type} [MeasurableSpace V] {Θ : Measure (ι → Clock)}
  [IsProbabilityMeasure Θ] {ν : Measure V} [IsProbabilityMeasure ν]
  {μ : Measure AxisZ} [IsProbabilityMeasure μ] {g : ℝ → ℝ}
  {Φ : ℝ → ℝ → ℝ} {q C δ M u : ℝ} {k : ℕ}

structure Ready (p : Panels) (μ : Measure AxisZ) (g : ℝ → ℝ)
    (Φ : ℝ → ℝ → ℝ) (q C : ℝ) (k : ℕ) (δ M u : ℝ) where
  an : Analytic p.S g Φ q C k
  speed : p.v = g 0
  fit : p.Fit an.c M δ
  dur : p.d = 1 ∨ p.d = 1/2
  law : SlabLaw μ p.S p.v Φ q C k
  quiet : Quiet μ
  size : an.Ready p.D p.Dbox u p.s
  budget : an.required p.D p.Dbox p.K u ≤ p.b.L
  reserve : ∀ i : Bool,
    Interior.exitError p.S (p.Dbox+1) C (u+M*(p.b.H i)^2) k + 3 ≤ p.b.R i

abbrev Runs (p : Panels) := Fin p.K × Fin p.K

namespace Ready
variable (r : p.Ready μ g Φ q C k δ M u)

include r in
lemma runs (hΘ : Coupled Θ μ p.core) (i : ι) :
    p.Cover Θ ν (Fintype.card p.Runs * (C*Real.exp (-u))) (fun X _ =>
      ∀ j n : ℕ, 1 ≤ n → j+n ≤ p.K →
      (∀ z, ¬ Launch (X i).1 (p.face j) z ∧ ¬ Launch (X i).1 (p.face (j+n)) z) ∧
      Marked (p.face j) (p.face (j+n)) (X i).1 ∧
      Parts.Comparison p.S p.v Φ q C k (p.face j) (n*p.s) p.z u (X i).1) := by
  let P (a : p.Runs) (X : ι → Clock) (_ : V) :=
    let j := a.1.val
    let n := a.2.val+1
    j+n ≤ p.K →
    (∀ z, ¬ Launch (X i).1 (p.face j) z ∧ ¬ Launch (X i).1 (p.face (j+n)) z) ∧
    Marked (p.face j) (p.face (j+n)) (X i).1 ∧
    Parts.Comparison p.S p.v Φ q C k (p.face j) (n*p.s) p.z u (X i).1
  have H (a : p.Runs) : p.Cover Θ ν (C*Real.exp (-u)) (P a) := by
    by_cases ha : a.1.val + (a.2.val+1) ≤ p.K
    · have ht : p.S.t₀ ≤ ((a.2.val+1:ℕ):ℝ)*p.s := r.size.base.trans
        (le_mul_of_one_le_left r.fit.hs.le (by exact_mod_cast Nat.succ_pos a.2.val))
      exact (old_slab r.law r.quiet hΘ i r.size.level r.fit.hs r.fit.hK ha ht p.z).mp
        fun _ _ h _ => h
    · have hp := zero_lt_one.trans_le r.an.hC
      refine ⟨univ,.univ,by simp; positivity,fun _ _ _ _ => Iff.rfl,?_⟩
      exact fun _ _ _ h => (ha h).elim
  refine (Cover.all H).mp ?_
  rintro X x h j (_|n) hn hj
  · omega
  · exact h (⟨j,by omega⟩,⟨n,by omega⟩) hj

include r in
lemma centres (hΘ : Coupled Θ μ p.core) (i : ι) :
    p.Cover Θ ν (Fintype.card p.Idx * (C*Real.exp (-u))) (fun X _ =>
      ∀ j < p.K, ∀ l ∈ p.grid,
        Parts.Comparison p.S p.v Φ q C k (p.face j) p.s (p.x l) u (X i).1) := by
  let P (b : p.Idx) (X : ι → Clock) (_ : V) :=
    Parts.Comparison p.S p.v Φ q C k (p.face b.1) p.s (p.x b.2.1) u (X i).1
  have H (b : p.Idx) : p.Cover Θ ν (C*Real.exp (-u)) (P b) := by
    have ht : p.S.t₀ ≤ ((1:ℕ):ℝ)*p.s := by simpa using r.size.base
    refine (old_slab r.law r.quiet hΘ i r.size.level r.fit.hs r.fit.hK
      (j := b.1) (n := 1) b.1.isLt ht (p.x b.2.1)).mp ?_
    intro X x h
    simpa only [Nat.cast_one,one_mul] using h.2.2
  exact (Cover.all H).mp fun X x h j hj l hl => h (⟨j,hj⟩,⟨l,hl⟩,false)

lemma inputs [Fintype ι] (hΘ : Coupled Θ μ p.core) :
    p.Cover Θ ν (Fintype.card ι * (Fintype.card p.Runs * (C*Real.exp (-u)) +
      Fintype.card p.Idx * (C*Real.exp (-u)))) (fun X _ => ∀ i, p.input r.an.c (X i).1) := by
  refine Cover.all (R := fun i X _ => p.input r.an.c (X i).1) fun i => ?_
  refine ((r.runs hΘ i).both (r.centres hΘ i)).mp ?_
  rintro X x ⟨hr,hc⟩
  apply r.an.input p rfl r.speed r.dur r.fit.hK r.size r.budget (X i).2
  · have hm := (hr 0 p.K r.fit.hK (by omega)).2.1
    rwa [Nat.zero_add,face_end r.fit.hK,p.face_first] at hm
  · intro j hj z
    rcases j with _|m
    · exact ((hr 0 1 le_rfl r.fit.hK).1 z).1
    · exact ((hr m 1 le_rfl hj).1 z).2
  · rw [← r.speed]
    exact hc
  · rw [← r.speed]
    exact fun j n hn hj => (hr j n hn hj).2.2

end Ready

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
