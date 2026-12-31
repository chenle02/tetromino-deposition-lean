/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FreshTransport

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

variable {J : Ω → Film} {D : Ω → Catalogue} {B : Catalogue → ℝ} {X : FilmL ρ}
  {L : Film × Film → Film} {Z : Ω × Ω → ℝ}

variable (hc : MarkedClocks α ρ frames flags)

lemma sub_times (hk : k < n) (l : Time) :
    (k:Time)*l+l+((n-(k+1):ℕ):Time)*l = (n:Time)*l := by
  have h : (k+1:ℕ)+(n-(k+1)) = n := Nat.add_sub_of_le hk
  have he := congrArg (fun a : ℕ => (a:Time)*l) h
  simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using he

lemma RecordModel.effect (hp : RecordModel P ρ J D B X)
    (t : Time) (hl : (n:Time)*l = s) (hk : k < n) :
    childEffect P D B t s ((k:Time)*l) l =ᵐ[P]
      ⇑(oneEffect hc t ((k:Time)*l) l (((n-(k+1):ℕ):Time)*l) X) ∘ J := by
  rw [← hl,← sub_times hk l]
  exact hp.child hc _ _ _ _

include hc in
lemma RecordModel.identity (hp : RecordModel P ρ J D B X)
    (t : Time) (hl : (n:Time)*l = s) (hk : k < n) :
    let U := childEffect P D B t s ((k:Time)*l) l
    MemLp U 2 P ∧ (∫ ω, U ω^2 ∂P) = ∫ ω, B (D ω)*U ω ∂P := by
  intro U
  have hu := hp.effect hc t hl hk
  exact ⟨(memLp_congr_ae hu).mpr ((Lp.memLp _).comp_measurePreserving hp.law),
    (transfer_sq hp.law hu).trans ((oneEffect_pair hc _ _ _ _ _).trans
      (transfer_inner hp.law hp.original hu).symm)⟩

lemma RecordModel.child_sum (hp : RecordModel P ρ J D B X)
    (hl : (n:Time)*l = s) (j : ℕ) :
    childEnergy P D B s l j n =
      ∑ i ∈ Finset.range j, soloLoss hc ((i:Time)*s) l n X := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => ?_
  exact transfer_sq hp.law (hp.effect hc ((i:Time)*s) hl (Finset.mem_range.mp hk))

end Chord

end TetrominoDeposition.Cell
