/-
Le Chen. At least half of the found words are regular, so the found event costs at most twice
the old event.
-/
module

public import TetrominoDeposition.Mix.VacancyFree
public import TetrominoDeposition.Mix.GoodClosure

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {s t : Time} {K : ℕ}

/-- Sum over the ordinary parts in D. -/
lemma fiber_sum (D : Set (List (Label K))) {f : List (Label (K+1)) → ℝ} (hf : Summable f) :
    HasSum (fun x => D.indicator
        (fun x => ∑' X : List (Label (K+1)), {X | dropVacancy K X = x}.indicator f X) x)
      (∑' X : List (Label (K+1)), {X | dropVacancy K X ∈ D}.indicator f X) := by
  have key := (hf.indicator {X | dropVacancy K X ∈ D}).hasSum.tsum_fiberwise (dropVacancy K)
  convert key using 1
  funext x
  rw [tsum_subtype (dropVacancy K ⁻¹' {x}) ({X | dropVacancy K X ∈ D}.indicator f)]
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx]
    refine tsum_congr fun X => ?_
    by_cases hX : dropVacancy K X = x
    · have h₁ : X ∈ {X | dropVacancy K X ∈ D} := by
        change dropVacancy K X ∈ D
        rwa [hX]
      rw [Set.indicator_of_mem (show X ∈ {X | dropVacancy K X = x} from hX),
        Set.indicator_of_mem (show X ∈ dropVacancy K ⁻¹' {x} from hX),Set.indicator_of_mem h₁]
    · rw [Set.indicator_of_notMem (show X ∉ {X | dropVacancy K X = x} from hX),
        Set.indicator_of_notMem (show X ∉ dropVacancy K ⁻¹' {x} from hX)]
  · rw [Set.indicator_of_notMem hx]
    refine (tsum_zero.symm.trans (tsum_congr fun X => ?_))
    by_cases hX : dropVacancy K X = x
    · have h₁ : X ∉ {X | dropVacancy K X ∈ D} := by
        change dropVacancy K X ∉ D
        rwa [hX]
      rw [Set.indicator_of_mem (show X ∈ dropVacancy K ⁻¹' {x} from hX),
        Set.indicator_of_notMem h₁]
    · rw [Set.indicator_of_notMem (show X ∉ dropVacancy K ⁻¹' {x} from hX)]

/-- The words whose ordinary part has a bad share of at most 1/2 are regular for at least half of
their mass. -/
theorem regular_half [NeZero K] (g : MarkedClocks α P N B) (hst : s ≤ t) (Λ r : ℝ)
    (D : Set (List (Label K))) (hD : ∀ x ∈ D, badShare α (t-s) Λ r K x ≤ 1/2) :
    ∑' X : List (Label (K+1)), {X | dropVacancy K X ∈ D}.indicator (wordMass α (t-s)) X ≤
      2*∑' X : List (Label (K+1)), {X | dropVacancy K X ∈ D ∧
        RegularShape Λ r (shape X)}.indicator (wordMass α (t-s)) X := by
  classical
  let w : List (Label (K+1)) → ℝ := wordMass α (t-s)
  have hw : Summable w := mass_summable _
  have w₀ (X : List (Label (K+1))) : 0 ≤ w X := word_nonneg _ X
  let bad : List (Label (K+1)) → ℝ := {X | ¬ RegularShape Λ r (shape X)}.indicator w
  have hbad : Summable bad := hw.indicator _
  have b₀ (X : List (Label (K+1))) : 0 ≤ bad X := Set.indicator_nonneg (fun X _ => w₀ X) X
  have bw (X : List (Label (K+1))) : bad X ≤ w X := Set.indicator_le_self' (fun X _ => w₀ X) X
  have h₁ := fiber_sum D hw
  have h₂ := fiber_sum D hbad
  have h₃ : ∑' X, {X | dropVacancy K X ∈ D}.indicator bad X ≤
      1/2*∑' X, {X | dropVacancy K X ∈ D}.indicator w X := by
    refine hasSum_le (fun x => ?_) h₂ (h₁.mul_left (1/2))
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx]
      have v := vacancy_sum g hst x
      change ∑' X, {X | dropVacancy K X = x}.indicator w X = _ at v
      rw [v]
      have hle : ∑' X, {X | dropVacancy K X = x}.indicator bad X ≤ wordMass α (t-s) x := by
        rw [← v]
        exact Summable.tsum_le_tsum (fun X => Set.indicator_le_indicator (bw X))
          (hbad.indicator _) (hw.indicator _)
      have hb := hD x hx
      have e : badShare α (t-s) Λ r K x =
          (∑' X, {X | dropVacancy K X = x}.indicator bad X)/wordMass α (t-s) x := by
        unfold badShare
        congr 1
        refine tsum_congr fun X => ?_
        simp only [bad,Set.indicator_indicator]
        rfl
      rcases (word_nonneg (α:=α) (t-s) x).eq_or_lt with h|h
      · rw [← h] at hle ⊢
        linarith
      · rw [e,div_le_iff₀ h] at hb
        exact hb
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,mul_zero]
  have h₄ : ∑' X, {X | dropVacancy K X ∈ D}.indicator w X =
      ∑' X, {X | dropVacancy K X ∈ D ∧ RegularShape Λ r (shape X)}.indicator w X +
        ∑' X, {X | dropVacancy K X ∈ D}.indicator bad X := by
    rw [← Summable.tsum_add (hw.indicator _) (hbad.indicator _)]
    refine tsum_congr fun X => ?_
    by_cases h₁ : dropVacancy K X ∈ D <;> by_cases h₂ : RegularShape Λ r (shape X) <;>
      simp [bad,h₁,h₂]
  change ∑' X, {X | dropVacancy K X ∈ D}.indicator w X ≤
    2*∑' X, {X | dropVacancy K X ∈ D ∧ RegularShape Λ r (shape X)}.indicator w X
  linarith

/-- The probability of a set of inner words, from the law of each word. -/
lemma part_law {L : ℕ} [NeZero L] {C : Set Ω} {G : Ω → List (Label L)} {c : ℝ} {h : Time}
    (hm : ∀ W, MeasurableSet {ω | G ω = W})
    (law : ∀ W, P.real {ω | ω ∈ C ∧ G ω = W} = c*wordMass α h W) (E : Set (List (Label L)))
    (hE : MeasurableSet {ω | ω ∈ C ∧ G ω ∈ E}) :
    P.real {ω | ω ∈ C ∧ G ω ∈ E} = c*∑' W, E.indicator (wordMass α h) W := by
  rw [atom_sum hE hm,← tsum_mul_left]
  refine tsum_congr fun W => ?_
  by_cases hW : W ∈ E
  · rw [Set.indicator_of_mem hW,← law W]
    congr 1
    ext ω
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2]; exact hW⟩,h.2⟩⟩
  · rw [Set.indicator_of_notMem hW,mul_zero,← measureReal_empty (μ:=P)]
    congr 1
    refine Set.eq_empty_iff_forall_notMem.2 fun ω h => hW ?_
    rw [← h.2]
    exact h.1.2

/-- **share_half.** -/
theorem share_half : HalfShare.{v} := by
  classical
  intro α Ω _ P _ N B mk d H _ s t T hst htT l Λ r g hl hΛ hr hh hs y u b hy hu X
  have hα : 0 < (α:ℝ) := by
    rcases α.2.1.eq_or_lt with h|h
    · rw [← h] at hh
      norm_num at hh
    · exact h
  have meas (f : List Launch → List Launch → List Launch → Prop) :
      MeasurableSet {ω | f (X t T ω) (X s t ω) (X 0 s ω)} := read_three mk d H hst htT f
  let Range : ℤ → ℕ → Prop := fun m K => d ≤ m+1 ∧ m+K+1 < d+H ∧ 2*l ≤ K ∧ K+2 ≤ 4*l
  let Few : (m : ℤ) → (K : ℕ) → List Launch → Prop := fun m K V =>
    badShare α (t-s) Λ r K (dropVacancy K (boxPart m K V)) ≤ 1/2 ∧
      (K:ℝ)*(t-s : Time)/2 ≤ (dropVacancy K (boxPart m K V)).length
  let Full : (m : ℤ) → (K : ℕ) → List Launch → Prop := fun m K V =>
    RegularShape Λ r (shape (boxPart m K V)) ∧
      1/(12*(α:ℝ)) ≤ allLayers r (shape (boxPart m K V))
  let At : Outside → List Launch → List Launch → List Launch → Prop := fun z U V R =>
    U = z.1 ∧ R = z.2.1 ∧ outerPart z.2.2.1 z.2.2.2.1 V = z.2.2.2.2
  let Fnd : Outside → Set Ω := fun z => {ω | At z (X t T ω) (X s t ω) (X 0 s ω) ∧
    Range z.2.2.1 z.2.2.2.1 ∧
    PlaceBox l y u b g (X t T ω) (X s t ω) (X 0 s ω) z.2.2.1 z.2.2.2.1 ∧
      Few z.2.2.1 z.2.2.2.1 (X s t ω)}
  let Old : Outside → Set Ω := fun z => {ω | At z (X t T ω) (X s t ω) (X 0 s ω) ∧
    Range z.2.2.1 z.2.2.2.1 ∧
    PlaceBox l y u b g (X t T ω) (X s t ω) (X 0 s ω) z.2.2.1 z.2.2.2.1 ∧
      Full z.2.2.1 z.2.2.2.1 (X s t ω)}
  have hOld (z : Outside) : MeasurableSet (Old z) := meas fun U V R => At z U V R ∧
    Range z.2.2.1 z.2.2.2.1 ∧ PlaceBox l y u b g U V R z.2.2.1 z.2.2.2.1 ∧
      Full z.2.2.1 z.2.2.2.1 V
  -- one box and one outside word
  have one (z : Outside) : P.real (Fnd z) ≤ 2*P.real (Old z) := by
    obtain ⟨U,R,m,K,O⟩ := z
    by_cases hR : Range m K
    swap
    · have : Fnd (U,R,m,K,O) = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun ω h => hR h.2.1
      rw [this,measureReal_empty]
      exact mul_nonneg (by norm_num) measureReal_nonneg
    have hK : NeZero K := ⟨by have := hR.2.2.1; omega⟩
    obtain ⟨c,hc₀,law⟩ := box_atom α Ω P N B mk d H s t T hst htT m K hR.1 hR.2.1 U R O
    let C : Set Ω := {ω | At (U,R,m,K,O) (X t T ω) (X s t ω) (X 0 s ω)}
    let G : Ω → List (Label (K+1)) := fun ω => boxPart m K (X s t ω)
    have hG (W : List (Label (K+1))) : MeasurableSet {ω | G ω = W} :=
      meas fun _ V _ => boxPart m K V = W
    have law' (W : List (Label (K+1))) :
        P.real {ω | ω ∈ C ∧ G ω = W} = c*wordMass α (t-s) W := by
      rw [← law W]
      congr 1
      ext ω
      exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩⟩
    let D : Set (List (Label K)) := {x | (∃ V, outerPart m K V = O ∧
      dropVacancy K (boxPart m K V) = x ∧ PlaceBox l y u b g U V R m K) ∧
      badShare α (t-s) Λ r K x ≤ 1/2 ∧ (K:ℝ)*(t-s : Time)/2 ≤ x.length}
    let E₁ : Set (List (Label (K+1))) := {W | dropVacancy K W ∈ D}
    let E₂ : Set (List (Label (K+1))) := {W | dropVacancy K W ∈ D ∧ RegularShape Λ r (shape W)}
    have m₁ : MeasurableSet {ω | ω ∈ C ∧ G ω ∈ E₁} :=
      meas fun U' V R' => At (U,R,m,K,O) U' V R' ∧ boxPart m K V ∈ E₁
    have m₂ : MeasurableSet {ω | ω ∈ C ∧ G ω ∈ E₂} :=
      meas fun U' V R' => At (U,R,m,K,O) U' V R' ∧ boxPart m K V ∈ E₂
    have s₁ : Fnd (U,R,m,K,O) ⊆ {ω | ω ∈ C ∧ G ω ∈ E₁} := by
      rintro ω ⟨ha,-,hp,hf⟩
      refine ⟨ha,⟨X s t ω,ha.2.2,rfl,?_⟩,hf⟩
      obtain ⟨e₁,e₂,-⟩ := ha
      simp only at e₁ e₂ hp
      rw [e₁,e₂] at hp
      exact hp
    have s₂ : {ω | ω ∈ C ∧ G ω ∈ E₂} ⊆ Old (U,R,m,K,O) := by
      rintro ω ⟨ha,⟨⟨V,h₁,h₂,h₃⟩,h₄,h₅⟩,h₆⟩
      refine ⟨ha,hR,?_,h₆,?_⟩
      · have := free_vacancy hy hu (h₁.trans ha.2.2.symm) h₂ h₃
        obtain ⟨e₁,e₂,-⟩ := ha
        simp only at e₁ e₂ ⊢
        rw [e₁,e₂]
        exact this
      · exact old_layers hα hh hΛ hr hl hR.2.2.1 hR.2.2.2 hs _ h₆ h₅
    calc P.real (Fnd (U,R,m,K,O)) ≤ P.real {ω | ω ∈ C ∧ G ω ∈ E₁} :=
          measureReal_mono s₁ (measure_ne_top _ _)
      _ = c*∑' W, E₁.indicator (wordMass α (t-s)) W := part_law hG law' E₁ m₁
      _ ≤ c*(2*∑' W, E₂.indicator (wordMass α (t-s)) W) :=
          mul_le_mul_of_nonneg_left (regular_half mk hst Λ r D fun x hx => hx.2.1) hc₀
      _ = 2*P.real {ω | ω ∈ C ∧ G ω ∈ E₂} := by
          rw [part_law hG law' E₂ m₂]
          ring
      _ ≤ 2*P.real (Old (U,R,m,K,O)) :=
          mul_le_mul_of_nonneg_left (measureReal_mono s₂ (measure_ne_top _ _)) (by norm_num)
  have cover : {ω | FoundIn α (t-s) d H l Λ r y u b g (X t T ω) (X s t ω) (X 0 s ω)} ⊆
      ⋃ z, Fnd z := by
    rintro ω ⟨h₁,A,i,m,K,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
    exact Set.mem_iUnion.2 ⟨(X t T ω,X 0 s ω,m,K,outerPart m K (X s t ω)),⟨rfl,rfl,rfl⟩,
      ⟨h₄,h₅,h₆,h₇⟩,⟨h₁,A,i,h₂,h₃⟩,h₈⟩
  have disj : Pairwise fun z z' => Disjoint (Old z) (Old z') := by
    rintro ⟨U,R,m,K,O⟩ ⟨U',R',m',K',O'⟩ hz
    refine Set.disjoint_left.2 ?_
    rintro ω ⟨⟨e₁,e₂,e₃⟩,-,n₁,-⟩ ⟨⟨e₁',e₂',e₃'⟩,-,n₂,-⟩
    obtain ⟨h₁,h₂⟩ := place_unique hy n₁ n₂
    simp only at e₁ e₂ e₃ e₁' e₂' e₃' h₁ h₂
    subst h₁ h₂
    exact hz (by rw [← e₁,← e₂,← e₃,← e₁',← e₂',← e₃'])
  have sub : ⋃ z, Old z ⊆ {ω | OldIn d H l Λ r (1/(12*(α:ℝ))) y u b g
      (X t T ω) (X s t ω) (X 0 s ω)} := by
    refine Set.iUnion_subset ?_
    rintro ⟨U,R,m,K,O⟩ ω ⟨-,⟨h₁,h₂,-,h₃⟩,⟨h₄,A,i,h₅,h₆⟩,h₇,h₈⟩
    exact ⟨h₄,A,i,m,K,h₅,h₆,h₁,h₂,by simp only at h₃; omega,h₇,h₈⟩
  have conv (S : Set Ω) : ENNReal.ofReal (2*P.real S) = 2*P S := by
    rw [ENNReal.ofReal_mul (by norm_num),ofReal_measureReal]
    norm_num
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) measureReal_nonneg)).1 ?_
  rw [conv,ofReal_measureReal]
  calc _ ≤ ∑' z, P (Fnd z) := (measure_mono cover).trans (measure_iUnion_le _)
    _ ≤ ∑' z, 2*P (Old z) := by
        refine tsum_le_tsum fun z => ?_
        rw [← conv,← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (one z)
    _ = 2*P (⋃ z, Old z) := by rw [ENNReal.tsum_mul_left,measure_iUnion disj hOld]
    _ ≤ _ := by gcongr

end TetrominoDeposition.Mix
