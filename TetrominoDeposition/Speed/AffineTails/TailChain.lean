/-
Le Chen. Unit (iii) AffineTails: finite-grid chain probability bound with a
terminal non-stop event `EndF` instead of `univ` at the end of the list. On a
list of stop labels `l` and terminal box label `i_end`, the chain probability
is bounded by `p^l.length` with no factor for the grid size or list count. Used
for the finite-grid piece decomposition where the terminal non-stop event
bounds the last piece.
-/
module

public import TetrominoDeposition.Speed.AffineTails.GridChain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

variable {S : Type v} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {N : S → Counts} {B : S → Bits}

/-- Chain with terminal event: on `[]` it is `EndF t i_end`; on `i :: l` it is the
finite union over `c ∈ Cand t` of `FStop t i c` and the chain for `l` from `c`. -/
def tailChain {γ ι Ω : Type*} (Cand : γ → Finset γ) (FStop : γ → ι → γ → Set Ω)
    (EndF : γ → ι → Set Ω) (i_end : ι) : γ → List ι → Set Ω
  | t, [] => EndF t i_end
  | t, i :: l => ⋃ c ∈ Cand t, (FStop t i c ∩ tailChain Cand FStop EndF i_end c l)

lemma tailChain_left_measurable {γ ι Ω : Type*} [MeasurableSpace Ω]
    (Cand : γ → Finset γ) (FStop : γ → ι → γ → Set Ω) (EndF : γ → ι → Set Ω)
    (M_left : γ → MeasurableSpace Ω)
    (hEndm : ∀ t i_end, MeasurableSet[M_left t] (EndF t i_end))
    (hFleft : ∀ t i c, c ∈ Cand t → MeasurableSet[M_left t] (FStop t i c))
    (hleft_mono : ∀ t c, c ∈ Cand t → ∀ {A : Set Ω},
      MeasurableSet[M_left c] A → MeasurableSet[M_left t] A) :
    ∀ (l : List ι) (i_end : ι) (t : γ), MeasurableSet[M_left t] (tailChain Cand FStop EndF i_end t l) := by
  intro l
  induction l with
  | nil => intro i_end t; exact hEndm t i_end
  | cons i l ih =>
      intro i_end t
      apply Finset.measurableSet_biUnion
      intro c hc
      have h1 : MeasurableSet[M_left t] (FStop t i c) := hFleft t i c hc
      have h2 : MeasurableSet[M_left c] (tailChain Cand FStop EndF i_end c l) := ih i_end c
      have h2' : MeasurableSet[M_left t] (tailChain Cand FStop EndF i_end c l) :=
        hleft_mono t c hc h2
      exact h1.inter h2'

lemma tailChain_measurable {γ ι Ω : Type*} [MeasurableSpace Ω]
    (Cand : γ → Finset γ) (FStop : γ → ι → γ → Set Ω) (EndF : γ → ι → Set Ω)
    (hEndm : ∀ t i_end, MeasurableSet (EndF t i_end))
    (hFmeas : ∀ t i c, MeasurableSet (FStop t i c)) :
    ∀ (l : List ι) (i_end : ι) (t : γ), MeasurableSet (tailChain Cand FStop EndF i_end t l) := by
  intro l
  induction l with
  | nil => intro i_end t; exact hEndm t i_end
  | cons i l ih =>
      intro i_end t
      apply Finset.measurableSet_biUnion
      intro c _
      exact (hFmeas t i c).inter (ih i_end c)

lemma tailChain_real_le {γ ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Cand : γ → Finset γ) (FStop : γ → ι → γ → Set Ω) (EndF : γ → ι → Set Ω)
    (M_left M_right : γ → MeasurableSpace Ω) {p : ℝ} (hp : 0 ≤ p)
    (hFmeas : ∀ t i c, MeasurableSet (FStop t i c))
    (hFleft : ∀ t i c, c ∈ Cand t → MeasurableSet[M_left t] (FStop t i c))
    (hFright : ∀ t i c, c ∈ Cand t → MeasurableSet[M_right c] (FStop t i c))
    (hFdisj : ∀ t i, (↑(Cand t) : Set γ).PairwiseDisjoint (FStop t i))
    (hEndamb : ∀ t i_end, MeasurableSet (EndF t i_end))
    (hEndm : ∀ t i_end, MeasurableSet[M_left t] (EndF t i_end))
    (hEndprob : ∀ t i_end, P.real (EndF t i_end) ≤ 1)
    (hleft_mono : ∀ t c, c ∈ Cand t → ∀ {A : Set Ω},
      MeasurableSet[M_left c] A → MeasurableSet[M_left t] A)
    (hmulR : ∀ c {A B : Set Ω}, MeasurableSet[M_right c] A → MeasurableSet[M_left c] B →
      P.real (A ∩ B) = P.real A * P.real B)
    (hone : ∀ t i, P.real (⋃ c ∈ Cand t, FStop t i c) ≤ p) :
    ∀ (l : List ι) (i_end : ι) (t : γ), P.real (tailChain Cand FStop EndF i_end t l) ≤ p ^ l.length := by
  intro l
  induction l with
  | nil =>
      intro i_end t
      simp only [tailChain, List.length_nil, pow_zero]
      exact hEndprob t i_end
  | cons i l ih =>
      intro i_end t
      have hAmeas : ∀ c ∈ Cand t, MeasurableSet (FStop t i c ∩ tailChain Cand FStop EndF i_end c l) := by
        intro c _
        exact (hFmeas t i c).inter (tailChain_measurable Cand FStop EndF hEndamb hFmeas l i_end c)
      have hAdisj : (↑(Cand t) : Set γ).PairwiseDisjoint
          (fun c => FStop t i c ∩ tailChain Cand FStop EndF i_end c l) := by
        intro c1 hc1 c2 hc2 hne
        have hd := hFdisj t i hc1 hc2 hne
        change Disjoint (FStop t i c1) (FStop t i c2) at hd
        apply Set.disjoint_left.mpr
        intro ω hω1 hω2
        exact Set.disjoint_left.mp hd hω1.1 hω2.1
      have hstep : P.real (tailChain Cand FStop EndF i_end t (i :: l)) ≤
          ∑ c ∈ Cand t, (P.real (FStop t i c) * p ^ l.length) := by
        rw [tailChain, measureReal_biUnion_finset hAdisj hAmeas]
        apply Finset.sum_le_sum
        intro c hc
        have heq : P.real (FStop t i c ∩ tailChain Cand FStop EndF i_end c l) =
            P.real (FStop t i c) * P.real (tailChain Cand FStop EndF i_end c l) :=
          hmulR c (hFright t i c hc)
            (tailChain_left_measurable Cand FStop EndF M_left hEndm hFleft hleft_mono l i_end c)
        rw [heq]
        exact mul_le_mul_of_nonneg_left (ih i_end c) measureReal_nonneg
      have hsumF : (∑ c ∈ Cand t, P.real (FStop t i c)) =
          P.real (⋃ c ∈ Cand t, FStop t i c) := by
        rw [measureReal_biUnion_finset (hFdisj t i) (fun c _ => hFmeas t i c)]
      have hLpow : 0 ≤ p ^ l.length := pow_nonneg hp _
      calc P.real (tailChain Cand FStop EndF i_end t (i :: l))
          ≤ ∑ c ∈ Cand t, (P.real (FStop t i c) * p ^ l.length) := hstep
        _ = (∑ c ∈ Cand t, P.real (FStop t i c)) * p ^ l.length := by
            rw [← Finset.sum_mul]
        _ = P.real (⋃ c ∈ Cand t, FStop t i c) * p ^ l.length := by rw [hsumF]
        _ ≤ p * p ^ l.length := mul_le_mul_of_nonneg_right (hone t i) hLpow
        _ = p ^ (i :: l).length := by rw [List.length_cons, pow_succ]; ring

/-- Terminal non-stop set: no high box test at any candidate grid cut in `Cand t`
on windows ending at `t`. -/
def endNonStop (P : Measure S) (N : S → Counts) (B : S → Bits)
    (read : Counts × Marks → ScoreField) (u ν h R : ℝ) (L : ℕ)
    (Cand : Time → Finset Time) (t : Time) (i : ℤ) : Set S :=
  (⋃ q ∈ Cand t, maxTestSet P N B read u ν h R L i q t)ᶜ

lemma mem_endNonStop {P : Measure S} {read : Counts × Marks → ScoreField} {u ν h R : ℝ} {L : ℕ}
    {Cand : Time → Finset Time} {t : Time} {i : ℤ} {ω : S} :
    ω ∈ endNonStop P N B read u ν h R L Cand t i ↔
      ∀ q ∈ Cand t, ω ∉ maxTestSet P N B read u ν h R L i q t := by
  simp only [endNonStop, Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
  constructor
  · intro h q hq hm
    exact h ⟨q, hq, hm⟩
  · intro h hbig
    obtain ⟨q, hq, hm⟩ := hbig
    exact h q hq hm

lemma endNonStop_past_meas {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (L : ℕ) (hL : 1 ≤ L) (Cand : Time → Finset Time) (t : Time) (i : ℤ) :
    MeasurableSet[pastScoreMs (N := N) (B := B) read t]
      (endNonStop P N B read u ν h R L Cand t i) := by
  apply MeasurableSet.compl
  apply Finset.measurableSet_biUnion
  intro q _
  exact maxTestSet_past_meas u ν h R L hL (le_refl t) i

lemma endNonStop_amb_meas {α : unitInterval} {read : Counts × Marks → ScoreField} (hread : Measurable read)
    (hM : MarkedClocks α P N B) (u ν h R : ℝ) (L : ℕ) (hL : 1 ≤ L)
    (Cand : Time → Finset Time) (t : Time) (i : ℤ) :
    MeasurableSet (endNonStop P N B read u ν h R L Cand t i) := by
  apply MeasurableSet.compl
  apply Finset.measurableSet_biUnion
  intro q _
  exact maxTestSet_amb_meas hread hM u ν h R L hL i q t

/-- Either terminal non-stop holds at `t` for box `i`, or there is a candidate
first-passage stop `c ∈ Cand t` for `fstopB`. -/
lemma endNonStop_or_fstopB {read : Counts × Marks → ScoreField}
    (u ν h R : ℝ) (L : ℕ) (Cand : Time → Finset Time) (t : Time) (i : ℤ) (ω : S) :
    ω ∈ endNonStop P N B read u ν h R L Cand t i ∨
      ∃ c ∈ Cand t, ω ∈ fstopB P N B read u ν h R L Cand t i c := by
  classical
  by_cases hex : ∃ q ∈ Cand t, ω ∈ maxTestSet P N B read u ν h R L i q t
  · apply Or.inr
    have hSne : ((Cand t).filter (fun q => ω ∈ maxTestSet P N B read u ν h R L i q t)).Nonempty := by
      obtain ⟨q, hq, hmax⟩ := hex
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hmax⟩⟩
    have hcmax_mem := Finset.max'_mem _ hSne
    have hcmax_pair := Finset.mem_filter.mp hcmax_mem
    refine ⟨(Cand t).filter (fun q => ω ∈ maxTestSet P N B read u ν h R L i q t) |>.max' hSne, hcmax_pair.1,
      (mem_fstopB (P := P) (read := read)).mpr ⟨hcmax_pair.2, ?_⟩⟩
    intro c' hc' hlt hmem
    have hc'high : c' ∈ (Cand t).filter (fun q => ω ∈ maxTestSet P N B read u ν h R L i q t) :=
      Finset.mem_filter.mpr ⟨hc', hmem⟩
    have hle := Finset.le_max' _ c' hc'high
    exact (lt_irrefl _ (lt_of_le_of_lt hle hlt))
  · apply Or.inl
    apply (mem_endNonStop (P := P) (read := read)).mpr
    intro q hq hmem
    exact hex ⟨q, hq, hmem⟩


/-- Probability bound `((2 * C_b + C_N)/M)^l.length` for `tailChain` with `fstopB`
and `endNonStop` on `candOn`. -/
lemma tailChainB_real_le {α : unitInterval} (hα : 0 < (α : ℝ))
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
        (Grid : Finset Time) (t : Time) (l : List ℤ) (i_end : ℤ),
          P.real (tailChain (candOn T κ L Grid)
            (fstopB P N B read u ν h ((C_thr + 1) * (L : ℝ)) L (candOn T κ L Grid))
            (endNonStop P N B read u ν h ((C_thr + 1) * (L : ℝ)) L (candOn T κ L Grid))
            i_end t l) ≤ ((2 * C_b + C_N) / M) ^ l.length := by
  obtain ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, hone_all⟩ :=
    one_stop_max_ratioB.{v} hα C_N hC_N u ν h hfrac_pos
  refine ⟨κ, C_b, C_thr, hκ1, hCb, hCthr, ?_⟩
  intro S _ P _ N B hM hd read hread hread_eq hvel M T D L
    hM1 hT hD hD_eq hL hLub hLnat Grid t l i_end
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM1
  have hp : (0 : ℝ) ≤ (2 * C_b + C_N) / M := by positivity
  apply tailChain_real_le P (candOn T κ L Grid)
    (fstopB P N B read u ν h ((C_thr + 1) * (L : ℝ)) L (candOn T κ L Grid))
    (endNonStop P N B read u ν h ((C_thr + 1) * (L : ℝ)) L (candOn T κ L Grid))
    (pastScoreMs (N := N) (B := B) read) (futScoreMs (N := N) (B := B) read) hp
  · intro t' i c
    exact fstopB_amb_meas hread hM u ν h ((C_thr + 1) * (L : ℝ)) L hLnat (candOn T κ L Grid) t' i c
  · intro t' i c hc
    exact fstopB_past_meas (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) L hLnat (candOn T κ L Grid)
      (fun c hc => mem_candOn_le (hq := hc)) hc i
  · intro t' i c hc
    exact fstopB_fut_meas (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) L hLnat (candOn T κ L Grid)
      (fun c hc => mem_candOn_le (hq := hc)) hc i
  · intro t' i
    exact fstopB_disj (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) L hLnat (candOn T κ L Grid) t' i
  · intro t' i_end
    exact endNonStop_amb_meas hread hM u ν h ((C_thr + 1) * (L : ℝ)) L hLnat (candOn T κ L Grid) t' i_end
  · intro t' i_end
    exact endNonStop_past_meas (P := P) (N := N) (B := B) (read := read) u ν h
      ((C_thr + 1) * (L : ℝ)) L hLnat (candOn T κ L Grid) t' i_end
  · intro t' i_end
    exact measureReal_le_one
  · intro t' c hc A hA
    exact pastScoreMs_mono (N := N) (B := B) (read := read) (mem_candOn_le (hq := hc)) hA
  · intro c A Bset hA hB
    exact fut_left_real_mul (P := P) (N := N) (B := B) hread_eq hM c hA hB
  · intro t' i
    by_cases hcond : (t' : ℝ) + (κ : ℝ) * (L : ℝ) ≤ 2 * T ∧ (t' : ℝ) ≤ T
    · exact hone_all S P N B hM hd read hread hread_eq hvel (candOn T κ L Grid) t' i
        hM1 hT hD hD_eq hL hLub hLnat (fun c hc => mem_candOn_le (hq := hc)) hcond.2 hcond.1
    · rw [candOn_empty_of_not_hor hcond]
      simpa using hp

end AffineTails
end TetrominoDeposition.Speed
