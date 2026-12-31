/-
Le Chen. Group events of K consecutive length-t subintervals on a global grid, their
probability lower bounds and L-group existence bounds. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioBlockProb

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace PhysicalScaleRatio

lemma time_ext {a b : Time} (h : (a : ℝ) = (b : ℝ)) : a = b := by
  exact_mod_cast h

lemma time_le {a b : Time} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b := by
  exact_mod_cast h

lemma time_le_add {a b : Time} (hb : 0 ≤ (b : ℝ)) : a ≤ a + b := by
  apply time_le
  push_cast
  linarith

lemma probReal_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 := by
  have hu : P.real (Set.univ : Set Ω) = 1 := by simp
  have hmono := measureReal_mono (μ := P) (show s ⊆ Set.univ from fun x _ => Set.mem_univ x)
  rw [hu] at hmono
  exact hmono

lemma RecProx.compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → Counts × Marks} {E : Set Ω} (hE : RecProx P f E) :
    RecProx P f Eᶜ := by
  obtain ⟨S, hS, he⟩ := hE
  refine ⟨Sᶜ, hS.compl, ?_⟩
  filter_upwards [he] with ω e
  simp only [Set.mem_compl_iff, Set.mem_preimage] at e ⊢
  exact not_congr e

lemma measurableSet_biInter_nat {Ω : Type*} [MeasurableSpace Ω]
    {s : Finset ℕ} {E : ℕ → Set Ω} (h : ∀ i, MeasurableSet (E i)) :
    MeasurableSet (⋂ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biInter_insert]
    exact (h i).inter ih

def subBlockEv {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits)
    (vr B δ η A Mp eps k : ℝ) (t u : Time) (K : ℕ) (i j : ℕ) : Set Ω :=
  blockMeasSet N M vr B δ η A Mp eps k
    (gridTime u t (i * K + j)) (gridTime u t (i * K + (j + 1)))

def groupGoodEv {Ω : Type*} (N : Ω → Counts) (M : Ω → Bits)
    (vr B δ η A Mp eps k : ℝ) (t u : Time) (K : ℕ) (i : ℕ) : Set Ω :=
  ⋂ j ∈ Finset.range K, subBlockEv N M vr B δ η A Mp eps k t u K i j

section GroupProb

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : unitInterval}
  {N : Ω → Counts} {M : Ω → Bits}

lemma subBlockEv_measurable (vr B δ η A Mp eps k : ℝ) (t u : Time) (K : ℕ)
    (hM : MarkedClocks α P N M) (i j : ℕ) :
    MeasurableSet (subBlockEv N M vr B δ η A Mp eps k t u K i j) :=
  blockMeasSet_measurable hM _ _ _ _ _ _ _ _ _ _

lemma groupGoodEv_measurable (vr B δ η A Mp eps k : ℝ) (t u : Time) (K : ℕ)
    (hM : MarkedClocks α P N M) (i : ℕ) :
    MeasurableSet (groupGoodEv N M vr B δ η A Mp eps k t u K i) :=
  measurableSet_biInter_nat fun j => subBlockEv_measurable (N := N) (M := M) vr B δ η A Mp eps k t u K hM i j

lemma subWindow_time_eqs (u t : Time) (n : ℕ) (c s_off : Time)
    (hcs : c + s_off = gridTime u t n) :
    ∃ s₀ t₀ : Time, s₀ ≤ t₀ ∧ c + s₀ = gridTime u t n ∧
      c + t₀ = gridTime u t (n + 1) := by
  have h1 : c + s_off = gridTime u t n := hcs
  have h2 : c + (s_off + t) = gridTime u t (n + 1) := by
    apply time_ext
    have hcsR := congrArg (fun x : Time => (x : ℝ)) hcs
    push_cast at hcsR ⊢
    simp only [gridTime_real] at hcsR ⊢
    push_cast at hcsR ⊢
    linarith
  exact ⟨s_off, s_off + t, time_le_add (a := s_off) (by simp : (0 : ℝ) ≤ (t : ℝ)), h1, h2⟩

lemma groupOffset_lo (u t : Time) (K i j : ℕ) (c s_off : Time)
    (hcs : c + s_off = gridTime u t (i * K)) :
    c + (s_off + gridTime 0 t j) = gridTime u t (i * K + j) := by
  apply time_ext
  have hcsR := congrArg (fun x : Time => (x : ℝ)) hcs
  push_cast at hcsR ⊢
  simp only [gridTime_real] at hcsR ⊢
  push_cast at hcsR ⊢
  linarith

lemma groupGoodEv_stoppedProx [IsProbabilityMeasure P] (hM : MarkedClocks α P N M)
    (vr B δ η A Mp eps k : ℝ) (t u : Time) (K : ℕ) (ht : 0 ≤ (t : ℝ)) (i : ℕ)
    (ucut : Time) (hucut : gridTime u t ((i + 1) * K) ≤ ucut) :
    RecProx P (preStopped N M ucut) (groupGoodEv N M vr B δ η A Mp eps k t u K i) := by
  rw [groupGoodEv]
  apply RecProx.of_finset
  intro j hj
  have hidx : i * K + (j + 1) ≤ (i + 1) * K := by
    have hjK := Finset.mem_range.mp hj
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hsub : subBlockEv N M vr B δ η A Mp eps k t u K i j =
      blockMeasSet N M vr B δ η A Mp eps k
        (gridTime u t (i * K + j)) (gridTime u t (i * K + (j + 1))) := rfl
  rw [hsub]
  exact blockMeasSet_stoppedProx hM vr B δ η A Mp eps k _ _ _
    (le_trans (gridTime_le ht hidx) hucut)

lemma groupGoodEv_resumeProx [IsProbabilityMeasure P] (hM : MarkedClocks α P N M)
    (vr B δ η A Mp eps k : ℝ) (t u : Time) (K : ℕ) (i : ℕ)
    (c s_off : Time) (hcs : c + s_off = gridTime u t (i * K)) :
    RecProx P (preResume N M c) (groupGoodEv N M vr B δ η A Mp eps k t u K i) := by
  rw [groupGoodEv]
  apply RecProx.of_finset
  intro j hj
  have hcs_j : c + (s_off + gridTime 0 t j) = gridTime u t (i * K + j) :=
    groupOffset_lo u t K i j c s_off hcs
  obtain ⟨s₀, t₀, hst, hlo, hhi⟩ := subWindow_time_eqs u t (i * K + j) c
    (s_off + gridTime 0 t j) hcs_j
  have hn : (i * K + j) + 1 = i * K + (j + 1) := by omega
  rw [hn] at hhi
  have hsub : subBlockEv N M vr B δ η A Mp eps k t u K i j =
      blockMeasSet N M vr B δ η A Mp eps k (c + s₀) (c + t₀) := by
    rw [hlo, hhi]
    rfl
  rw [hsub]
  exact blockMeasSet_resumeProx hM vr B δ η A Mp eps k c s₀ t₀ hst

lemma groupGoodEv_prob_ge [IsProbabilityMeasure P] (hM : MarkedClocks α P N M)
    (vr B δ η A Mp eps k : ℝ) (t u : Time) (K : ℕ) (ht : 0 ≤ (t : ℝ)) (i : ℕ)
    {p : ℝ} (hp : 0 < p)
    (hblock : ∀ a : Time, p / 2 ≤ P.real
      (blockMeasSet N M vr B δ η A Mp eps k a (a + t))) :
    (p / 2) ^ K ≤ P.real (groupGoodEv N M vr B δ η A Mp eps k t u K i) := by
  classical
  have hsub_prod := measureReal_prod_of_interval_prox hM
    (fun j : ℕ => subBlockEv N M vr B δ η A Mp eps k t u K i j)
    (fun j => gridTime u t (i * K + j)) (fun j => gridTime u t (i * K + (j + 1)))
    (by
      intro a b hab
      apply gridTime_le ht
      omega)
    (by
      intro j
      exact blockMeasSet_stoppedProx hM vr B δ η A Mp eps k
        (gridTime u t (i * K + j)) (gridTime u t (i * K + (j + 1)))
        (gridTime u t (i * K + (j + 1))) le_rfl)
    (by
      intro j c s_off hcs
      obtain ⟨s₀, t₀, hst, hlo, hhi⟩ := subWindow_time_eqs u t (i * K + j) c s_off hcs
      have hn : (i * K + j) + 1 = i * K + (j + 1) := by omega
      rw [hn] at hhi
      have hsub : subBlockEv N M vr B δ η A Mp eps k t u K i j =
          blockMeasSet N M vr B δ η A Mp eps k (c + s₀) (c + t₀) := by
        rw [hlo, hhi]
        rfl
      rw [hsub]
      exact blockMeasSet_resumeProx hM vr B δ η A Mp eps k c s₀ t₀ hst) K
  have hgeq : (groupGoodEv N M vr B δ η A Mp eps k t u K i) =
      ⋂ j ∈ Finset.range K, subBlockEv N M vr B δ η A Mp eps k t u K i j := rfl
  rw [hgeq, hsub_prod]
  have hterm : ∀ j ∈ Finset.range K, (p / 2) ≤ P.real
      (subBlockEv N M vr B δ η A Mp eps k t u K i j) := by
    intro j hj
    have hwin : gridTime u t (i * K + (j + 1)) = gridTime u t (i * K + j) + t := by
      apply time_ext
      push_cast
      simp only [gridTime_real]
      push_cast
      ring
    have hsub : subBlockEv N M vr B δ η A Mp eps k t u K i j =
        blockMeasSet N M vr B δ η A Mp eps k (gridTime u t (i * K + j))
          (gridTime u t (i * K + j) + t) := by
      rw [subBlockEv, hwin]
    rw [hsub]
    exact hblock (gridTime u t (i * K + j))
  have hprod := Finset.prod_le_prod₀ (s := Finset.range K)
    (f := fun _ : ℕ => p / 2)
    (g := fun j => P.real (subBlockEv N M vr B δ η A Mp eps k t u K i j))
    (by intro j _; positivity) hterm
  simpa only [Finset.prod_const, Finset.card_range] using hprod

end GroupProb

end PhysicalScaleRatio

end TetrominoDeposition.Cell
