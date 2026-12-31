/-
Le Chen. B09 canonical route cut positions: existence and uniqueness of modCutPos at each cut
time and layer bit on a fixed physical route.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusCuts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace PhysicalModulus

lemma modCutPos_false_iff {n : Counts} {b : Marks} {s t : Time} {cs : List ℤ}
    {x y q p : ℤ} {r : Time} :
    modCutPos n b s t cs x y q r false p ↔ modOrdCut n b s t cs x y q r p := by
  exact Iff.rfl

lemma modCutPos_true_cases {n : Counts} {b : Marks} {s t : Time} {cs : List ℤ}
    {x y q p : ℤ} {r : Time}
    (h : modCutPos n b s t cs x y q r true p) :
    (r = s ∧ modOrdCut n b s t cs x y q r p) ∨
      (∃ r₀ : Time, s ≤ r₀ ∧ r₀ < r ∧
        ∀ r' : Time, r₀ ≤ r' → r' < r → s ≤ r' →
          modOrdCut n b s t cs x y q r' p) := by
  exact h

lemma modCutPos_unique {n : Counts} {bm : Bits} {s t : Time} {cs : List ℤ}
    {x y q p₁ p₂ : ℤ} {r : Time} {e : Bool}
    (h₁ : modCutPos n (marks bm) s t cs x y q r e p₁)
    (h₂ : modCutPos n (marks bm) s t cs x y q r e p₂) : p₁ = p₂ := by
  cases e with
  | false => exact modOrdCut_unique_at h₁ h₂
  | true =>
    have hc₁ := modCutPos_true_cases h₁
    have hc₂ := modCutPos_true_cases h₂
    rcases hc₁ with ⟨hrs₁, ho₁⟩ | ⟨r₀₁, hs₀₁, hr₀₁, hev₁⟩
    · rcases hc₂ with ⟨hrs₂, ho₂⟩ | ⟨r₀₂, hs₀₂, hr₀₂, hev₂⟩
      · exact modOrdCut_unique_at ho₁ ho₂
      · have hle : r ≤ r₀₂ := by rw [hrs₁]; exact hs₀₂
        have hlt : r < r := lt_of_le_of_lt hle hr₀₂
        exact absurd hlt (lt_irrefl r)
    · rcases hc₂ with ⟨hrs₂, ho₂⟩ | ⟨r₀₂, hs₀₂, hr₀₂, hev₂⟩
      · have hle : r ≤ r₀₁ := by rw [hrs₂]; exact hs₀₁
        have hlt : r < r := lt_of_le_of_lt hle hr₀₁
        exact absurd hlt (lt_irrefl r)
      · rcases le_total r₀₁ r₀₂ with hle | hle
        · have hm1 := hev₁ r₀₂ hle hr₀₂ hs₀₂
          have hm2 := hev₂ r₀₂ le_rfl hr₀₂ hs₀₂
          exact modOrdCut_unique_at hm1 hm2
        · have hm1 := hev₁ r₀₁ le_rfl hr₀₁ hs₀₁
          have hm2 := hev₂ r₀₁ hle hr₀₁ hs₀₁
          exact modOrdCut_unique_at hm1 hm2

lemma exists_modCutPos {n : Counts} {bm : Bits} {s t : Time} {cs : List ℤ}
    {x y q : ℤ} {r : Time} (h : Route n (marks bm) s y (Ioc s t) cs x q)
    (hr : r ∈ Icc s t) (e : Bool) :
    ∃ p : ℤ, modCutPos n (marks bm) s t cs x y q r e p := by
  cases e with
  | false =>
    obtain ⟨p, hp⟩ := modOrdCut_of_route hr.1 hr.2 h
    exact ⟨p, hp⟩
  | true =>
    by_cases hslt : s < r
    · have hleft : (Ioc s t : Set Time) ⊆ Ioi s := fun v hv => hv.1
      have hbase : ∀ r' : Time, r' ∈ Ico s r → Ioc s r' ⊆ Ioc s t := by
        intro r' hr' v hv
        exact ⟨hv.1, le_trans hv.2 (le_trans (le_of_lt hr'.2) hr.2)⟩
      obtain ⟨r₀, z, l, es, dB, dA, hr₀s, hr₀r, hIH⟩ :=
        cut_interval_const h hleft hslt hbase
      refine ⟨z, Or.inr ⟨r₀, hr₀s, hr₀r, ?_⟩⟩
      intro r' hr₀' hr'lt hsr'
      have hws := hIH r' hr₀' hr'lt
      have hew : (Ioc s t ∩ Ioi r') = Ioc r' t := by
        ext v
        constructor
        · intro hv
          exact ⟨hv.2, hv.1.2⟩
        · intro hv
          have hsv : s < v := lt_of_le_of_lt hsr' hv.1
          exact ⟨⟨hsv, hv.2⟩, hv.1⟩
      have hl' : Route n (marks bm) r' y (Ioc r' t) l z dB := by
        rw [← hew]
        exact hws.1
      exact ⟨l, es, dB, dA, hl', hws.2.1, hws.2.2.1, hws.2.2.2⟩
    · have hrs : r = s := le_antisymm (le_of_not_gt hslt) hr.1
      obtain ⟨p, hp⟩ := modOrdCut_of_route hr.1 hr.2 h
      exact ⟨p, Or.inl ⟨hrs, hp⟩⟩

noncomputable def cutPosOf {n : Counts} {bm : Bits} {s t : Time} {cs : List ℤ}
    {x y q : ℤ} (h : Route n (marks bm) s y (Ioc s t) cs x q)
    (r : Time) (e : Bool) (hr : r ∈ Icc s t) : ℤ :=
  Classical.choose (exists_modCutPos h hr e)

lemma cutPosOf_spec {n : Counts} {bm : Bits} {s t : Time} {cs : List ℤ}
    {x y q : ℤ} (h : Route n (marks bm) s y (Ioc s t) cs x q)
    (r : Time) (e : Bool) (hr : r ∈ Icc s t) :
    modCutPos n (marks bm) s t cs x y q r e (cutPosOf h r e hr) :=
  Classical.choose_spec (exists_modCutPos h hr e)

lemma modCutPos_iff_cutPosOf {n : Counts} {bm : Bits} {s t : Time} {cs : List ℤ}
    {x y q p : ℤ} {r : Time} (h : Route n (marks bm) s y (Ioc s t) cs x q)
    (e : Bool) (hr : r ∈ Icc s t) :
    modCutPos n (marks bm) s t cs x y q r e p ↔ p = cutPosOf h r e hr := by
  constructor
  · intro hp
    exact modCutPos_unique hp (cutPosOf_spec h r e hr)
  · intro heq
    rw [heq]
    exact cutPosOf_spec h r e hr

/-- Junction of an ordinary cut lies in weightsAt for the later and earlier pieces. -/
lemma modOrdCut_later_weight {n : Counts} {b : Marks} {s r t : Time}
    {cs : List ℤ} {x y q p : ℤ} (hcut : modOrdCut n b s t cs x y q r p) :
    ∃ qB : ℤ, qB ∈ weightsAt n b r t p y ∧
      ∃ qA : ℤ, qA ∈ weightsAt n b s r x p ∧ q = qA + qB := by
  obtain ⟨l, es, dB, dA, hl, he, hcs, hq⟩ := hcut
  refine ⟨dB, ⟨l, hl⟩, dA, ⟨es, he⟩, ?_⟩
  omega

end PhysicalModulus

end TetrominoDeposition.Cell
