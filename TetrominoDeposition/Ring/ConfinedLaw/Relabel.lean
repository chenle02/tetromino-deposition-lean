/-
Le Chen. Relabel the marked clocks together on an injective interval. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConfinedLaw.Target
public import TetrominoDeposition.Ring.Lift.Period
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Ring.Confined

open Graphical Lift

variable {L : ℕ} [NeZero L] {a d : ℤ}

lemma rep_permutation (hinj : InjOn (fun z : ℤ => (z : ZMod L)) (Icc a d)) :
    ∃ σ : Equiv.Perm ℤ, ∀ z ∈ Icc a d, σ z = rep L z := by
  have hi : Injective (fun z : Icc a d => rep L z.val) := by
    intro i j hij
    exact Subtype.ext (hinj i.property j.property (ZMod.val_injective L (Int.ofNat_inj.mp hij)))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun z : Icc a d => z.val) _ Subtype.val_injective hi
  exact ⟨σ,fun z hz => hσ ⟨z,hz⟩⟩

def reCounts (σ : Equiv.Perm ℤ) (m : Counts) : Counts := m ∘ σ

def reBits (σ : Equiv.Perm ℤ) (r : Cell.Bits) : Cell.Bits := fun p => r (σ p.1,p.2)

lemma reCounts_regular (σ : Equiv.Perm ℤ) {m : Counts} (hm : regular m) :
    regular (reCounts σ m) := by
  intro i
  obtain ⟨h₀,hm,hc,hf,hj⟩ := hm (σ i)
  refine ⟨h₀,hm,hc,hf,fun t ht => ⟨(hj t ht).1,fun j hj' => ?_⟩⟩
  exact (hj t ht).2 (σ j) (σ.injective.ne hj')

lemma relabel_inputs (σ : Equiv.Perm ℤ) {S : Type*} [MeasurableSpace S] {P : Measure S}
    {N : S → Counts} {B : S → Cell.Bits} {α : unitInterval}
    (h : MarkedClocks α P N B) :
    MarkedClocks α P (reCounts σ ∘ N) (reBits σ ∘ B) := by
  have mc : Measurable (reCounts σ) := Measurable.of_eval fun i => measurable_pi_apply _
  have mb : Measurable (reBits σ) := Measurable.of_eval fun p => measurable_pi_apply _
  have hi : Injective (fun p : ℤ × ℕ => (σ p.1,p.2)) :=
    fun p q he => Prod.ext (σ.injective (Prod.mk.inj he).1) (Prod.mk.inj he).2
  obtain ⟨⟨hm,hr,hx,hj,hl⟩,hb,hnb,hu,hv⟩ := h
  exact ⟨⟨mc.comp hm,hr.mono fun ω hw i => hw (σ i),
    hx.precomp σ.injective,fun i => hj (σ i),fun i => hl (σ i)⟩,
    mb.comp hb,hnb.comp mc mb,hu.precomp hi,fun p => hv (σ p.1,p.2)⟩

omit [NeZero L] in
lemma localData_relabel {J : Set ℤ} {σ : Equiv.Perm ℤ} (he : ∀ z ∈ J, σ z = rep L z)
    (s t : Time) (m : Counts) (r : Cell.Bits) :
    localData J s t (rep L) m r = localData J s t id (reCounts σ m) (reBits σ r) := by
  funext o
  rcases o with ⟨⟨z,e⟩,u,v⟩
  dsimp only [localData,Cell.region]
  by_cases hz : z ∈ J
  · rw [← he z hz]
    rfl
  · classical
    by_cases huv : u = v
    · subst v
      simp only [tsub_self,ite_self]
    · have hh : ¬(u ≤ v ∧ Ioc u v ⊆ (if z ∈ J then Ioc s t else ∅)) := by
        rintro ⟨hle,hsub⟩
        rw [ite_eq_right hz] at hsub
        exact hsub (show v ∈ Ioc u v from ⟨hle.lt_of_ne huv,le_rfl⟩)
      rw [ite_eq_right hh,ite_eq_right hh]

end TetrominoDeposition.Ring.Confined
