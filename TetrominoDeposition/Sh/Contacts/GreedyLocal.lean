/-
Le Chen. T:sh-order. Locality and the disjoint clock windows for a list of failed
slabs. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Cell.BoxRedraw
public import TetrominoDeposition.Cell.LocalTests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Cell (ClockField Bits fieldOf)
open Cell.BoxRedraw (strip)
open Cell.SpatialTest (IsLocal)

/-- Index p increases in backward age. Physical time saturates at zero. -/
def blockEnd (s₀ ℓ : Time) (p : ℕ) : Time := s₀ - (p : Time) * ℓ

lemma blockEnd_anti (s₀ ℓ : Time) : Antitone (blockEnd s₀ ℓ) := by
  intro p q hpq
  exact tsub_le_tsub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpq) bot_le) s₀

/-- Every slab from p through m-1 has a failure at some level j ≤ J. -/
def allBad (E : ℕ → ℕ → Set ClockField) (m J p : ℕ) : Set ClockField :=
  {x | ∀ q : ℕ, p ≤ q → q < m → ∃ j ≤ J, x ∈ E q j}

variable {B : Set ℤ} {s₀ ℓ : Time} {m J L : ℕ} {E : ℕ → ℕ → Set ClockField}

/-- Even a final test extending below slab m stays inside the enlarged
window of (L+1)m slabs. No constraint on the spatial set B is needed. -/
lemma allBad_local (p : ℕ) (hJ : 2 ^ J ≤ m)
    (hE : ∀ q < m, ∀ j ≤ J, IsLocal
      (strip B (blockEnd s₀ ℓ (q + L * 2^j)) (blockEnd s₀ ℓ q)) (E q j)) :
    IsLocal (strip B (blockEnd s₀ ℓ ((L+1)*m)) (blockEnd s₀ ℓ p)) (allBad E m J p) := by
  let I := {q : ℕ // p ≤ q ∧ q < m}
  let F := fun q : I => ⋃ j : Fin (J+1), E q.1 j.1
  have one (q : I) : IsLocal
      (strip B (blockEnd s₀ ℓ ((L+1)*m)) (blockEnd s₀ ℓ p)) (F q) := by
    refine IsLocal.iUnion fun j : Fin (J+1) => ?_
    have hj : j.val ≤ J := Nat.le_of_lt_succ j.isLt
    have hp : 2 ^ j.val ≤ m := (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans hJ
    have hi : q.val + L * 2^j.val ≤ (L+1)*m := by
      rw [add_mul,one_mul,add_comm (L*m)]
      exact Nat.add_le_add q.property.2.le (Nat.mul_le_mul_left L hp)
    refine (hE q.val q.property.2 j.val hj).mono ?_
    intro z r hr
    exact ⟨hr.1,(blockEnd_anti s₀ ℓ hi).trans_lt hr.2.1,
      hr.2.2.trans (blockEnd_anti s₀ ℓ q.property.1)⟩
  choose D mD hD using one
  refine ⟨⋂ q, D q,MeasurableSet.iInter mD,?_⟩
  rw [preimage_iInter]
  ext x
  constructor
  · intro hx
    refine mem_iInter.mpr fun q => ?_
    rw [← hD q]
    obtain ⟨j,hj,he⟩ := hx q.val q.property.1 q.property.2
    exact mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_of_le hj⟩,he⟩
  · intro hx q hpq hqm
    let r : I := ⟨q,hpq,hqm⟩
    have hr := mem_iInter.mp hx r
    rw [← hD r] at hr
    obtain ⟨j,hj⟩ := mem_iUnion.mp hr
    exact ⟨j.val,Nat.le_of_lt_succ j.isLt,hj⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}

/-- Keep the first failed test and discard every slab whose observations
could overlap it. For each fixed j the two retained events are independent:
the common boundary belongs only to the remaining time window. -/
lemma allBad_step (hc : MarkedClocks α P N M) (hJ : 2 ^ J ≤ m)
    (hE : ∀ q < m, ∀ j ≤ J, IsLocal
      (strip B (blockEnd s₀ ℓ (q + L * 2^j)) (blockEnd s₀ ℓ q)) (E q j))
    {p : ℕ} (hp : p < m) :
    P {ω | fieldOf (N ω) (M ω) ∈ allBad E m J p} ≤
      ∑ j ∈ Finset.range (J+1), P {ω | fieldOf (N ω) (M ω) ∈ E p j} *
        P {ω | fieldOf (N ω) (M ω) ∈ allBad E m J (p + L * 2^j)} := by
  let G := fun j : ℕ => {ω | fieldOf (N ω) (M ω) ∈ E p j ∧
    fieldOf (N ω) (M ω) ∈ allBad E m J (p + L * 2^j)}
  have sub : {ω | fieldOf (N ω) (M ω) ∈ allBad E m J p} ⊆
      ⋃ j ∈ Finset.range (J+1), G j := by
    intro ω hω
    obtain ⟨j,hj,he⟩ := hω p le_rfl hp
    refine mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),he,?_⟩
    intro q hq hqm
    exact hω q ((Nat.le_add_right p _).trans hq) hqm
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ G).trans
    (le_of_eq (Finset.sum_congr rfl ?_)))
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  obtain ⟨U,hU,eU⟩ := hE p hp j hj'
  obtain ⟨V,hV,eV⟩ := allBad_local (p + L * 2^j) hJ hE
  let cut := blockEnd s₀ ℓ (p + L * 2^j)
  have hd : ∀ z, Disjoint (strip B cut (blockEnd s₀ ℓ p) z)
      (strip B (blockEnd s₀ ℓ ((L+1)*m)) cut z) :=
    fun _ => Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.1.not_ge h₂.2.2
  unfold G
  rw [eU,eV]
  exact (Cell.region_pair hc _ _ hd).measure_inter_preimage_eq_mul U V hU hV

end TetrominoDeposition.Sh.Contacts
