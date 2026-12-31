/-
Le Chen. Unit (iii) AffineTails: explicit trace of grid cuts for `chainSet`
(first-passage chains with terminal `univ`), prefix monotonicity of `chainSet`,
and chain probability bound for box-family `fstopJ` on candidate sets `Cand`.
-/
module

public import TetrominoDeposition.Speed.AffineTails.ShiftChain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

/-- Explicit cut trace witnessing `chainSet` membership. -/
inductive chainTrace {S : Type v} (Cand : Time → Finset Time) (FStop : Time → ℤ → Time → Set S)
    (ω : S) : Time → List ℤ → List Time → Prop
  | nil {t : Time} : chainTrace Cand FStop ω t [] []
  | cons {t c : Time} {i : ℤ} {l : List ℤ} {cs : List Time}
      (hc : c ∈ Cand t) (hF : ω ∈ FStop t i c) (hrest : chainTrace Cand FStop ω c l cs) :
      chainTrace Cand FStop ω t (i :: l) (c :: cs)

lemma chainTrace_of_chainSet {S : Type v} {Cand : Time → Finset Time}
    {FStop : Time → ℤ → Time → Set S} {ω : S} :
    ∀ (l : List ℤ) (t : Time), ω ∈ chainSet Cand FStop t l →
      ∃ cs : List Time, chainTrace Cand FStop ω t l cs := by
  intro l
  induction l with
  | nil => intro t _; exact ⟨[], .nil⟩
  | cons i l ih =>
      intro t hmem
      simp only [chainSet, Set.mem_iUnion, exists_prop, Set.mem_inter_iff] at hmem
      obtain ⟨c, hc, hF, hrest⟩ := hmem
      obtain ⟨cs, hcs⟩ := ih c hrest
      exact ⟨c :: cs, .cons hc hF hcs⟩

lemma chainSet_of_chainTrace {S : Type v} {Cand : Time → Finset Time}
    {FStop : Time → ℤ → Time → Set S} {ω : S} {t : Time} {l : List ℤ} {cs : List Time}
    (h : chainTrace Cand FStop ω t l cs) : ω ∈ chainSet Cand FStop t l := by
  induction h with
  | nil => simp only [chainSet, Set.mem_univ]
  | cons hc hF hrest ih =>
      simp only [chainSet, Set.mem_iUnion, exists_prop, Set.mem_inter_iff]
      exact ⟨_, hc, hF, ih⟩

lemma chainTrace_length {S : Type v} {Cand : Time → Finset Time}
    {FStop : Time → ℤ → Time → Set S} {ω : S} {t : Time} {l : List ℤ} {cs : List Time}
    (h : chainTrace Cand FStop ω t l cs) : cs.length = l.length := by
  induction h with
  | nil => rfl
  | cons hc hF hrest ih => simp [ih]

/-- `chainSet` membership survives dropping suffixes of the list. -/
lemma chainSet_take_subset {γ ι Ω : Type*} (Cand : γ → Finset γ)
    (FStop : γ → ι → γ → Set Ω) (l : List ι) (m : ℕ) (t : γ) :
    chainSet Cand FStop t l ⊆ chainSet Cand FStop t (l.take m) := by
  induction m generalizing l t with
  | zero => intro ω _; simp only [List.take_zero, chainSet, Set.mem_univ]
  | succ m ih =>
      intro ω hω
      cases l with
      | nil => simp [chainSet]
      | cons i l =>
          simp only [List.take_succ_cons, chainSet, Set.mem_iUnion, exists_prop, Set.mem_inter_iff] at hω ⊢
          obtain ⟨c, hc, hF, hrest⟩ := hω
          exact ⟨c, hc, hF, ih l c hrest⟩

lemma chainSet_take_mem {γ ι Ω : Type*} (Cand : γ → Finset γ)
    (FStop : γ → ι → γ → Set Ω) (l : List ι) (m : ℕ) (t : γ) {ω : Ω}
    (hω : ω ∈ chainSet Cand FStop t l) : ω ∈ chainSet Cand FStop t (l.take m) :=
  chainSet_take_subset Cand FStop l m t hω

/-- Probability bound `p^l.length` for `chainSet` with `fstopJ` on box family
`BoxAt` and generic candidate sets `Cand`. -/
lemma chainSetJ_real_le {α : unitInterval} (hα : 0 < (α : ℝ))
    (C_N : ℝ) (hC_N : 0 < C_N) (u ν h : ℝ) (hfrac_pos : 0 < h) :
    ∃ (κ : ℕ) (C_b C_thr : ℝ), 1 ≤ κ ∧ 0 < C_b ∧ 0 < C_thr ∧
      ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → Counts) (B : S → Bits) (_hM : MarkedClocks α P N B) (_hd : NearbySpec.{v} C_N)
        (read : Counts × Marks → ScoreField) (_hread : Measurable read)
        (_hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
        (_hvel : ∀ θ' : ℝ, |θ'| ≤ h → velocity P N (marks ∘ B) (u + θ') =
          velocity P N (marks ∘ B) u + ν * θ')
        {M T D : ℝ} {L : ℕ}
        (_hM1 : (1 : ℝ) ≤ M) (_hT : 1 ≤ T) (_hD : 1 ≤ D)
        (_hD_eq : D = horizonScale (affineMean P N B u) T)
        (_hL : M * D ≤ (L : ℝ)) (_hLub : (L : ℝ) < M * D + 1) (_hLnat : 1 ≤ L)
        (Cand : Time → Finset Time) (_hCand_le : ∀ t' c, c ∈ Cand t' → c ≤ t')
        (_hCand_hor : ∀ t', (∃ c, c ∈ Cand t') →
          (t' : ℝ) ≤ T ∧ (t' : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T)
        (BoxAt : Time → ℤ → Finset ℤ) (ycAt ydefAt : Time → ℤ → ℤ)
        (_hBcard : ∀ t' i, ((BoxAt t' i).card : ℝ) ≤ (L : ℝ) + 1)
        (_hBdist : ∀ t' i, ∀ y ∈ BoxAt t' i, |((y : ℝ)) - ((ycAt t' i : ℤ) : ℝ)| ≤ (L : ℝ))
        (_hydef : ∀ t' i, ydefAt t' i ∈ BoxAt t' i)
        (t : Time) (l : List ℤ),
          P.real (chainSet Cand
            (fun t' i c => fstopJ P N B read u ν h ((C_thr + 1) * (L : ℝ)) (BoxAt t' i) Cand t' c)
            t l) ≤ ((2 * C_b + C_N) / M) ^ l.length := by
  obtain ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, hone_all⟩ :=
    one_stop_max_ratioJ.{v} hα C_N hC_N u ν h hfrac_pos
  refine ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, ?_⟩
  intro S _ P _ N B hM hd read hread hread_eq hvel M T D L
    hM1 hT hD hD_eq hL hLub hLnat Cand hCand_le hCand_hor BoxAt ycAt ydefAt hBcard hBdist hydef t l
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  have hp : (0 : ℝ) ≤ (2 * C_b + C_N) / M := by positivity
  have hJne : ∀ t' i, (BoxAt t' i).Nonempty := fun t' i => ⟨ydefAt t' i, hydef t' i⟩
  apply chainSet_real_le P Cand
    (fun t' i c => fstopJ P N B read u ν h ((C_thr + 1) * (L : ℝ)) (BoxAt t' i) Cand t' c)
    (pastScoreMs (N := N) (B := B) read) (futScoreMs (N := N) (B := B) read) hp
  · intro t' i c
    exact fstopJ_amb_meas hread hM u ν h ((C_thr + 1) * (L : ℝ)) (BoxAt t' i) (hJne t' i) Cand t' c
  · intro t' i c hc
    exact fstopJ_past_meas (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) (BoxAt t' i) (hJne t' i) Cand (fun c hc => hCand_le t' c hc) hc
  · intro t' i c hc
    exact fstopJ_fut_meas (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) (BoxAt t' i) (hJne t' i) Cand (fun c hc => hCand_le t' c hc) hc
  · intro t' i
    exact fstopJ_disj (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) (BoxAt t' i) Cand t'
  · intro t' c hc A hA
    exact pastScoreMs_mono (N := N) (B := B) (read := read) (hCand_le t' c hc) hA
  · intro c A Bset hA hB
    exact fut_left_real_mul (P := P) (N := N) (B := B) hread_eq hM c hA hB
  · intro t' i
    by_cases hne : ∃ c, c ∈ Cand t'
    · have hor := hCand_hor t' hne
      exact hone_all S P N B hM hd read hread hread_eq hvel Cand t'
        hM1 hT hD hD_eq hL hLub hLnat (fun c hc => hCand_le t' c hc) hor.1 hor.2
        (BoxAt t' i) (ycAt t' i) (ydefAt t' i) (hBcard t' i) (hBdist t' i) (hydef t' i)
    · have hCe : Cand t' = (∅ : Finset Time) := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro hmem
        exact hne hmem
      rw [hCe]
      simpa using hp

lemma chainSetJ_amb_meas {α : unitInterval} {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}
    (hread : Measurable read) (hM : MarkedClocks α P N B)
    (u ν h R : ℝ) (BoxAt : Time → ℤ → Finset ℤ) (hJne : ∀ t i, (BoxAt t i).Nonempty)
    (Cand : Time → Finset Time) (t : Time) (l : List ℤ) :
    MeasurableSet (chainSet Cand
      (fun t' i c => fstopJ P N B read u ν h R (BoxAt t' i) Cand t' c) t l) := by
  apply chainSet_measurable
  intro t' i c
  exact fstopJ_amb_meas hread hM u ν h R (BoxAt t' i) (hJne t' i) Cand t' c

end AffineTails
end TetrominoDeposition.Speed
