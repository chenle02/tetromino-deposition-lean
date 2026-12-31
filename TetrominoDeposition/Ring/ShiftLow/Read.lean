/-
Le Chen. Counting exactly the launches available in the projected region. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ShiftLow.Requests
public import TetrominoDeposition.Ring.ConfinedLaw.Relabel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Intervals

open Graphical Lift Shortfall Confined

open scoped Classical in
def projected (L : ℕ) (J : Set ℤ) (s t : Time) (p : Cell.Tag) : Set Time :=
  if p.1 ∈ rep L '' J then Ioc s t else ∅

variable {L : ℕ} {J : Set ℤ} {s t u : Time} {σ : Equiv.Perm ℤ}
  {n : Counts} {m : Cell.Bits} {x q : ℤ} {cs : List ℤ}

/-- Relabel the field only after observing it on actual representatives.
Injectivity gives a permutation extending that labelling on the lifts. -/
lemma extend_rep [NeZero L] (hj : InjOn (fun x : ℤ => (x : ZMod L)) J) :
    ∃ σ : Equiv.Perm ℤ, ∀ x ∈ J, σ x = rep L x := by
  have hi : Injective (fun x : J => (x.val : ZMod L)) :=
    fun x y h => Subtype.ext (hj x.property y.property h)
  have : Finite J := Finite.of_injective _ hi
  have hr : Injective (fun x : J => rep L x.val) :=
    fun x y h => hi (ZMod.val_injective L (Int.ofNat_inj.mp h))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun x : J => x.val) _ Subtype.val_injective hr
  exact ⟨σ,fun x hx => hσ ⟨x,hx⟩⟩

private lemma observation {a : Time} {e : Bool} (he : ∀ x ∈ J, σ x = rep L x)
    (hx : x ∈ J) (ha : s ≤ a) (hau : a < u) (hu : u ≤ t) :
    0 < Cell.region (projected L J s t) (Cell.fieldOf n m) ((rep L x,e),a,u) ↔
      Cell.fieldOf (reCounts σ n) (reBits σ m) (x,e) a <
        Cell.fieldOf (reCounts σ n) (reBits σ m) (x,e) u := by
  have hp : (rep L x) ∈ rep L '' J := mem_image_of_mem _ hx
  have hb : Ioc a u ⊆ projected L J s t (rep L x,e) := by
    simp only [projected,ite_eq_left hp]
    exact Ioc_subset_Ioc ha hu
  simp only [Cell.region,ite_eq_left (And.intro hau.le hb),Nat.sub_pos_iff_lt]
  rw [← he x hx]
  rfl

/-- Every queried bin is available because its launch lift belongs to
the visited set and its two time cuts lie in the supplied window. -/
lemma asks_iff (he : ∀ x ∈ J, σ x = rep L x)
    (hv : seen x (visits x cs) ⊆ J) (hu : u ≤ t) :
    asks L (Cell.region (projected L J s t) (Cell.fieldOf n m)) s cs u x q ↔
      request (Cell.fieldOf (reCounts σ n) (reBits σ m)) s cs u x q := by
  induction cs generalizing x q u with
  | nil => simp only [asks,request]
  | cons c cs ih =>
    rw [visits,seen_cons,insert_subset_iff] at hv
    rw [asks,request]
    refine exists_congr fun e => exists_congr fun r => and_congr_right fun _ =>
      and_congr_right fun hs => and_congr_right fun hr => ?_
    exact and_congr (observation he hv.1 hs hr hu) (ih hv.2 (hr.le.trans hu))

end TetrominoDeposition.Ring.Intervals
