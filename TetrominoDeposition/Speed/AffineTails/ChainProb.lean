/-
Le Chen. Abstract first-passage chain probability bound on a finite grid:
for a prescribed list of labels, the chain event is a finite disjoint union over
grid cuts of (first-stop set at that cut and label, remaining chain from that cut).
Independence between the right σ-algebra at the cut and the left σ-algebra bounds
its probability by p^(length of list) with no factor for the grid size or list count.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Speed.AffineTails

/-- Chain events for prescribed labels. On `[]` it is `univ`; on `i :: l` it is the
finite union over candidate cuts `c` of `FStop t i c` intersected with the chain
for `l` starting at cut `c`. -/
def chainSet {γ ι Ω : Type*} (Cand : γ → Finset γ) (FStop : γ → ι → γ → Set Ω) :
    γ → List ι → Set Ω
  | _, [] => Set.univ
  | t, i :: l => ⋃ c ∈ Cand t, (FStop t i c ∩ chainSet Cand FStop c l)

lemma chainSet_left_measurable {γ ι Ω : Type*} [MeasurableSpace Ω]
    (Cand : γ → Finset γ) (FStop : γ → ι → γ → Set Ω)
    (M_left : γ → MeasurableSpace Ω)
    (hFleft : ∀ t i c, c ∈ Cand t → MeasurableSet[M_left t] (FStop t i c))
    (hleft_mono : ∀ t c, c ∈ Cand t → ∀ {A : Set Ω},
      MeasurableSet[M_left c] A → MeasurableSet[M_left t] A) :
    ∀ (l : List ι) (t : γ), MeasurableSet[M_left t] (chainSet Cand FStop t l) := by
  intro l
  induction l with
  | nil => intro t; exact MeasurableSet.univ
  | cons i l ih =>
      intro t
      apply Finset.measurableSet_biUnion
      intro c hc
      have h1 : MeasurableSet[M_left t] (FStop t i c) := hFleft t i c hc
      have h2 : MeasurableSet[M_left c] (chainSet Cand FStop c l) := ih c
      have h2' : MeasurableSet[M_left t] (chainSet Cand FStop c l) :=
        hleft_mono t c hc h2
      exact h1.inter h2'

lemma chainSet_measurable {γ ι Ω : Type*} [MeasurableSpace Ω]
    (Cand : γ → Finset γ) (FStop : γ → ι → γ → Set Ω)
    (hFmeas : ∀ t i c, MeasurableSet (FStop t i c)) :
    ∀ (l : List ι) (t : γ), MeasurableSet (chainSet Cand FStop t l) := by
  intro l
  induction l with
  | nil => intro t; exact MeasurableSet.univ
  | cons i l ih =>
      intro t
      apply Finset.measurableSet_biUnion
      intro c _
      exact (hFmeas t i c).inter (ih c)

/-- Probability bound `p ^ l.length` for a prescribed chain, given a one-stop
bound `P.real (⋃ c ∈ Cand t, FStop t i c) ≤ p`, disjointness of first-stop sets
in the cut `c`, and the left/right product measure rule. -/
lemma chainSet_real_le {γ ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Cand : γ → Finset γ) (FStop : γ → ι → γ → Set Ω)
    (M_left M_right : γ → MeasurableSpace Ω) {p : ℝ} (hp : 0 ≤ p)
    (hFmeas : ∀ t i c, MeasurableSet (FStop t i c))
    (hFleft : ∀ t i c, c ∈ Cand t → MeasurableSet[M_left t] (FStop t i c))
    (hFright : ∀ t i c, c ∈ Cand t → MeasurableSet[M_right c] (FStop t i c))
    (hFdisj : ∀ t i, (↑(Cand t) : Set γ).PairwiseDisjoint (FStop t i))
    (hleft_mono : ∀ t c, c ∈ Cand t → ∀ {A : Set Ω},
      MeasurableSet[M_left c] A → MeasurableSet[M_left t] A)
    (hmulR : ∀ c {A B : Set Ω}, MeasurableSet[M_right c] A → MeasurableSet[M_left c] B →
      P.real (A ∩ B) = P.real A * P.real B)
    (hone : ∀ t i, P.real (⋃ c ∈ Cand t, FStop t i c) ≤ p) :
    ∀ (l : List ι) (t : γ), P.real (chainSet Cand FStop t l) ≤ p ^ l.length := by
  intro l
  induction l with
  | nil =>
      intro t
      simp only [chainSet, List.length_nil, pow_zero]
      rw [probReal_univ]
  | cons i l ih =>
      intro t
      have hAmeas : ∀ c ∈ Cand t, MeasurableSet (FStop t i c ∩ chainSet Cand FStop c l) := by
        intro c _
        exact (hFmeas t i c).inter (chainSet_measurable Cand FStop hFmeas l c)
      have hAdisj : (↑(Cand t) : Set γ).PairwiseDisjoint
          (fun c => FStop t i c ∩ chainSet Cand FStop c l) := by
        intro c1 hc1 c2 hc2 hne
        have hd := hFdisj t i hc1 hc2 hne
        change Disjoint (FStop t i c1) (FStop t i c2) at hd
        apply Set.disjoint_left.mpr
        intro ω hω1 hω2
        exact Set.disjoint_left.mp hd hω1.1 hω2.1
      have hstep : P.real (chainSet Cand FStop t (i :: l)) ≤
          ∑ c ∈ Cand t, (P.real (FStop t i c) * p ^ l.length) := by
        rw [chainSet, measureReal_biUnion_finset hAdisj hAmeas]
        apply Finset.sum_le_sum
        intro c hc
        have heq : P.real (FStop t i c ∩ chainSet Cand FStop c l) =
            P.real (FStop t i c) * P.real (chainSet Cand FStop c l) :=
          hmulR c (hFright t i c hc)
            (chainSet_left_measurable Cand FStop M_left hFleft hleft_mono l c)
        rw [heq]
        exact mul_le_mul_of_nonneg_left (ih c) measureReal_nonneg
      have hsumF : (∑ c ∈ Cand t, P.real (FStop t i c)) =
          P.real (⋃ c ∈ Cand t, FStop t i c) := by
        rw [measureReal_biUnion_finset (hFdisj t i) (fun c _ => hFmeas t i c)]
      have hLpow : 0 ≤ p ^ l.length := pow_nonneg hp _
      calc P.real (chainSet Cand FStop t (i :: l))
          ≤ ∑ c ∈ Cand t, (P.real (FStop t i c) * p ^ l.length) := hstep
        _ = (∑ c ∈ Cand t, P.real (FStop t i c)) * p ^ l.length := by
            rw [← Finset.sum_mul]
        _ = P.real (⋃ c ∈ Cand t, FStop t i c) * p ^ l.length := by rw [hsumF]
        _ ≤ p * p ^ l.length := mul_le_mul_of_nonneg_right (hone t i) hLpow
        _ = p ^ (i :: l).length := by rw [List.length_cons, pow_succ]; ring

end TetrominoDeposition.Speed.AffineTails
