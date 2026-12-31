/-
Le Chen. Unit (iii) AffineTails lower tail: fresh restart from a suffix-selected
input site (`low_iter_prefix_reads`, using `picked_prefix_reads` which takes a
disjoint partition over finitely supported integer starts and `Reads.indep`
from `Diagram.clock_cut` at deterministic clock cut `α * (c:ℝ)`), and the
centred window score bound when extending a window to the left by a stay
(`wScoreR_low_step_le`, via `lineScore_mono_window`).
-/

module

public import TetrominoDeposition.Speed.AffineTails.LTLowOneStop
public import TetrominoDeposition.Speed.AffineTails.MonoPiece

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

lemma wScoreR_low_step_le {S : Type v} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (u ν : ℝ) (y : ℤ) {a_lo a_sh e0 : Time} (hlo : a_lo ≤ a_sh) (hsh_e : a_sh ≤ e0)
    {ω : S} (hω : good (N ω) ∧ exactDepth (N ω)) :
    wScoreR P N B read u ν 0 y (wCT a_sh e0) ω -
        (((a_sh : ℝ) - (a_lo : ℝ)) * velocity P N (marks ∘ B) u) ≤
      wScoreR P N B read u ν 0 y (wCT a_lo e0) ω := by
  have hmono := lineScore_mono_window (n := N ω) (b := marks (B ω)) (y := y) (u := u)
    hω.1 hω.2 hsh_e hlo le_rfl
  have h1 := wScoreR_lineScore_eq (P := P) (N := N) (B := B) hread_eq u ν y
    (le_trans hlo hsh_e) hω.1 hω.2
  have h2 := wScoreR_lineScore_eq (P := P) (N := N) (B := B) hread_eq u ν y hsh_e hω.1 hω.2
  linarith only [hmono, h1, h2]

lemma low_iter_prefix_reads {α : unitInterval} (hα : 0 < (α : ℝ)) {S : Type v} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits}
    {read : Counts × Marks → ScoreField}
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) (u ν : ℝ) {K M ε : ℝ}
    {a0 c e0 : Time} (ha0c : a0 ≤ c) (hce : c ≤ e0) (hc0 : 0 ≤ (c : ℝ)) {y : ℤ} {A : Set S}
    (ha : (ltDiagram α hα P N B hM).Reads
      ((ltDiagram α hα P N B hM).future ((α : ℝ) * (c : ℝ))) A)
    (hs : ∀ᵐ ω ∂P, ω ∈ A → -(2 * K) ≤ wScoreR P N B read u ν 0 y (wCT c e0) ω)
    (hi : ∀ x : ℤ, P.real {ω | wScoreR P N B read u ν 0 x (wCT a0 c) ω < -M} ≤ ε) :
    P.real (A ∩ {ω | wScoreR P N B read u ν 0 y (wCT a0 e0) ω < -(M + 2 * K)}) ≤
      ε * P.real A := by
  classical
  let X := ltDiagram α hα P N B hM
  have hk : X.KernelInput := kernelInput_of_model X lineInput.{v}
  have hceR : (c : ℝ) ≤ (e0 : ℝ) := by exact_mod_cast hce
  have hαc0 : (0 : ℝ) ≤ (α : ℝ) * (c : ℝ) := mul_nonneg hα.le hc0
  have hαe0c : (0 : ℝ) ≤ (α : ℝ) * ((e0 : ℝ) - (c : ℝ)) :=
    mul_nonneg hα.le (sub_nonneg.mpr hceR)
  refine picked_prefix_reads (hM := hM) (t := (α : ℝ) * (c : ℝ))
    (R := fun x : ℤ => {ω : S | ∃ q : ℤ,
      passage (N ω) (marks (B ω)) c e0 x y = (↑q : WithBot ℤ) ∧
      -(2 * K) ≤ (q : ℝ) + u * ((x : ℝ) - (y : ℝ)) -
        ((e0 : ℝ) - (c : ℝ)) * velocity P N (marks ∘ B) u})
    (L := fun x : ℤ => {ω | wScoreR P N B read u ν 0 x (wCT a0 c) ω < -M}) ha ?_ ?_ ?_ ?_ hi
  · intro x
    apply Diagram.reads_exists
    intro q
    have hslab := slab_eq_phys X hα hce
    have hs_sees : X.Sees (X.future ((α : ℝ) * (c : ℝ))) ((α : ℝ) * (c : ℝ))
        ((α : ℝ) * ((e0 : ℝ) - (c : ℝ))) :=
      X.future_sees lineInput.{v} hk hαc0 le_rfl _
    exact passage_const_reads (X := X) hce hslab hs_sees hk hαc0 hαe0c x y q _
  · intro x
    exact wCT_lt_reads_past hread_eq hM u ν (-M) x ha0c hc0 le_rfl
  · filter_upwards [search_event (cell_inputs hM).1, hs] with ω hω hsω
    intro hAω
    have hsuf := hsω hAω
    obtain ⟨x, q, hpass, hval⟩ :=
      max_witness_passage (w := (⟨(c, e0), hce⟩ : Window)) (u := u) (y := y) hω.1 hω.2
    have hws := wScoreR_lineScore_eq (P := P) (N := N) (B := B) hread_eq u ν y hce hω.1 hω.2
    have hws_val : wScoreR P N B read u ν 0 y (wCT c e0) ω =
        (q : ℝ) + u * ((x : ℝ) - (y : ℝ)) - ((e0 : ℝ) - (c : ℝ)) * velocity P N (marks ∘ B) u := by
      rw [hws, ← hval]
    refine ⟨x, q, hpass, ?_⟩
    rw [← hws_val]
    exact hsuf
  · filter_upwards [search_event (cell_inputs hM).1] with ω hω
    intro hAω hD i hRi
    obtain ⟨q, hpass_r, hrq⟩ := hRi
    obtain ⟨xin, ql, hpql, hfl⟩ :=
      max_witness_passage (w := (⟨(a0, c), ha0c⟩ : Window)) (u := u) (y := i) hω.1 hω.2
    have hj := join_bound (n := N ω) (b := marks (B ω)) hω.1 ha0c hce (x := xin) (z := i) (y := y)
    rw [hpql, hpass_r, ← WithBot.coe_add] at hj
    have hne_f : passage (N ω) (marks (B ω)) a0 e0 xin y ≠ (⊥ : WithBot ℤ) := by
      intro hb
      rw [hb] at hj
      simp at hj
    obtain ⟨qfull, hqfull⟩ := WithBot.ne_bot_iff_exists.mp hne_f
    have hpf : passage (N ω) (marks (B ω)) a0 e0 xin y = (↑qfull : WithBot ℤ) := hqfull.symm
    rw [hpf, WithBot.coe_le_coe] at hj
    have hjR : (ql : ℝ) + (q : ℝ) ≤ (qfull : ℝ) := by exact_mod_cast hj
    have hpay := pay_mem_lineScore_le (u := u) (w := (⟨(a0, e0), le_trans ha0c hce⟩ : Window))
      hω.1 hω.2 hpf
    have hws_full := wScoreR_lineScore_eq (P := P) (N := N) (B := B) hread_eq u ν y
      (le_trans ha0c hce) hω.1 hω.2
    have hws_pref := wScoreR_lineScore_eq (P := P) (N := N) (B := B) hread_eq u ν i ha0c hω.1 hω.2
    have hval_pref : wScoreR P N B read u ν 0 i (wCT a0 c) ω =
        (ql : ℝ) + u * ((xin : ℝ) - (i : ℝ)) -
          ((c : ℝ) - (a0 : ℝ)) * velocity P N (marks ∘ B) u := by
      rw [hws_pref, ← hfl]
    change wScoreR P N B read u ν 0 i (wCT a0 c) ω < -M
    change wScoreR P N B read u ν 0 y (wCT a0 e0) ω < -(M + 2 * K) at hD
    linarith only [hD, hval_pref, hpay, hrq, hjR, hws_full]

end AffineTails
end TetrominoDeposition.Speed
