/-
Le Chen. Avoidance on both faces and comparisons with every rival. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.SeeWide
public import TetrominoDeposition.Shells.Diameter.Threshold

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

variable {U : Region} {a T b w u t z : ℝ} {m : ℕ} {l : Layout m} {r : Fin m → ℝ}
  {s : AxisZ → ℝ} {floor : Option ℝ} {I : Set ℤ}

def misses (U : Region) (X : AxisZ) (p : History) : Prop :=
  ∀ j, let c := probe (before U.lo) (after U.hi) j X
       c ∈ Icc (before U.lo) (after U.hi) → p.site c ∉ U.sites

lemma misses_iff {X : AxisZ} {p : History} (hX : RegularAxis X) (hp : p.Valid X none) :
    misses U X p ↔ Avoids U p := by
  constructor
  · intro h c _ hc hs
    obtain ⟨j,_,h₁,h₂,he,_⟩ := probe_pair hX hp hp (.inl rfl) hc.1 (after U.hi)
    exact h j ⟨h₁,h₂.trans hc.2⟩ (he.symm ▸ hs)
  · intro h j
    exact h _ (probe_isLayer (.inl rfl) (.inr (.inl rfl)) j X)

lemma Visible.misses_event {p : AxisZ → History} (hp : Observed id p) :
    Visible id (fun X => misses U X (p X)) := by
  refine Visible.all fun j => Visible.imp (Visible.of_meas ?_) (Visible.neg (Visible.of_meas ?_))
  · exact (probe_read _ _ j).inside _ _
  · exact (Set.to_countable U.sites).measurableSet.preimage (hp.site _ (probe_read _ _ j))

lemma Visible.level (hs : Measurable s) :
    Visible id (fun X => ∀ y, floor = some y → y ≤ s X) := by
  cases floor with
  | none =>
    simp only [reduceCtorEq,IsEmpty.forall_iff,forall_const]
    exact Visible.const _
  | some y =>
    simp only [Option.some.injEq,forall_eq']
    exact Visible.of_meas (measurableSet_le measurable_const hs)

lemma Visible.clears (hs : Measurable s) :
    Visible id (fun X => Clears a T (l.price r) U floor X (s X)) := by
  refine (Visible.level hs).and ?_
  have H : Visible id (fun X => ∃ p z, Scores (slab a T X) (l.price r) p z ∧
      misses U X p ∧ s X < z) :=
    Visible.score measurable_id measurable_const fun p z hp hz =>
      (Visible.misses_event hp).and (Visible.of_meas (measurableSet_lt hs hz))
  refine H.neg.congr fun X hX => ⟨?_,?_⟩
  · intro h p z hp hu
    exact le_of_not_gt fun hz => h ⟨p,z,hp,(misses_iff hX hp.1.1).mpr hu,hz⟩
  · rintro h ⟨p,z,hp,hu,hz⟩
    exact hz.not_ge (h p z hp ((misses_iff hX hp.1.1).mp hu))

lemma sees_leads : ∃ A, Reads (Leads a T (l.price r) U floor b) A := by
  have h : Visible id (Leads a T (l.price r) U floor b) :=
    Visible.score measurable_id measurable_const fun _ _ _ hs =>
      Visible.clears (hs.sub measurable_const)
  exact h

end TetrominoDeposition.Shells.Diameter
