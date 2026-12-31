/-
Le Chen. Proof: E:mix-44 on the film. A path over the window (-T, 0) of
the film, cut at equal ages, passes through sites of the same route of the second record, so
it pays for the variation of its bins. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PathCostTarget
public import TetrominoDeposition.Mix.Interior.Pieces
public import TetrominoDeposition.Shells.Interior.TwinVariation
import TetrominoDeposition.Mix.Interior.Bridge
import TetrominoDeposition.Shells.LineInput.Closure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Interior

open Graphical (Time)
open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Diameter
open Shells.Interior (variation twinBins TwinControl twin_panel_sum jumpSize)

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {w : S × S} {p : History}

/-- The word of a cut path. -/
lemma cut_word {Y : AxisZ} (hc : Cutting Y) (hp : p.Valid Y none) {c : Layer}
    (h : p.On none c) :
    p.word = (p.restrict p.first c).word ++ (p.restrict c p.last).word := by
  have e := congrArg History.word (hc.2.1 p none hp c h)
  rw [← e]
  simp [History.word, History.join]

/-- The site of a path of the film at a cut is the site of its route. -/
lemma site_cut (hc : Cutting (film X w)) (hn : Graphical.good (X.N w.2)) {r t : Time}
    (hrt : r ≤ t) (hp : p.Across (film X w) none (before (-(t:ℝ))) (before (-((0:Time):ℝ)))) :
    Cell.modOrdCut (X.N w.2) (Cell.marks (X.B w.2)) 0 t p.word p.finish p.start p.reward r
      (p.site (before (-(r:ℝ)))) := by
  have b1 : before (-(t:ℝ)) ≤ before (-(r:ℝ)) :=
    Prod.Lex.toLex_mono ⟨neg_le_neg (NNReal.coe_le_coe.2 hrt), le_rfl⟩
  have b2 : before (-(r:ℝ)) ≤ before (-((0:Time):ℝ)) :=
    Prod.Lex.toLex_mono ⟨neg_le_neg (NNReal.coe_le_coe.2 zero_le), le_rfl⟩
  have hon : p.On none (before (-(r:ℝ))) :=
    ⟨.inl rfl, hp.2.1.trans_le b1, b2.trans hp.2.2.ge⟩
  have A1 := splice_restrict hc hp.1 (.inl rfl) (.inl rfl)
    (show p.Within (before (-(t:ℝ))) (before (-(r:ℝ))) from ⟨hp.2.1.le, b1, hon.2.2⟩)
  have A2 := splice_restrict hc hp.1 (.inl rfl) (.inl rfl)
    (show p.Within (before (-(r:ℝ))) (before (-((0:Time):ℝ))) from ⟨hon.2.1, b2, hp.2.2.ge⟩)
  have key : ∀ (s u : Time) (q : History), s ≤ u →
      q.Across (film X w) none (before (-(u:ℝ))) (before (-(s:ℝ))) →
      (q.word, q.finish, q.reward) ∈
        Graphical.routes (X.N w.2) (Cell.marks (X.B w.2)) s u q.start := by
    intro s u q hsu hq
    rw [← (passageAgreement (X.N w.2) hn (X.B w.2) (Cell.stored X.N X.B w.1) s u hsu q.start).1]
    exact ⟨q, hq, rfl, rfl⟩
  have R1 := key r t _ hrt A1.1
  have R2 := key 0 r _ zero_le A2.1
  have hs : p.start = p.site (before (-(t:ℝ))) := by rw [splice_start hc hp.1, hp.2.1]
  have hf : p.finish = p.site (before (-((0:Time):ℝ))) := by rw [History.finish, hp.2.2]
  have hw := cut_word hc hp.1 hon
  have hr := splice_reward_cut hc hp.1 hon
  rw [hp.2.1, hp.2.2] at hw hr
  rw [A1.2.1, A1.2.2, ← hs] at R1
  rw [A2.2.1, A2.2.2, ← hf] at R2
  exact ⟨_, _, _, _, R1, R2, hw, hr.trans (add_comm _ _)⟩

/-- **E:mix-44 on one sample.** -/
theorem pays_control (hc : Cutting (film X w)) (hn : Graphical.good (X.N w.2)) {l A K R : ℝ}
    {m : ℕ} {F : Finset ℝ} (hl : 0 < l) (hA : 0 < A)
    (hF : ∀ y : ℤ, |(y:ℝ)| ≤ R → ∃ c ∈ F, c ≤ y ∧ (y:ℝ) ≤ c + A ^ 2)
    (hw : w.2 ∈ paysPieces X 0 l A K m m F) :
    TwinControl (film X w) (-(m * (l / X.α))) (l / X.α) (filmSpeed X) R (A ^ 2) (A / X.d)
      (2 * K + 1 / 4) m := by
  intro p hp hs
  have hα := X.pos
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hW : 0 < A ^ 2 := by positivity
  have hT : 0 < l / X.α := div_pos hl hα
  have hml : 0 ≤ (m:ℝ) * l := by positivity
  obtain ⟨h₁, h₂, -⟩ := twin_panel_sum hc hT hp (filmSpeed X)
  have ep : (X.physical (m * l) : ℝ) = m * (l / X.α) := by
    rw [physical_real X hml, mul_div_assoc]
  have hp' : p.Across (film X w) none (before (-(X.physical (m * l) : ℝ)))
      (before (-((0:Time):ℝ))) := by
    rw [ep, NNReal.coe_zero, neg_zero]
    have := hp
    rwa [panel, neg_add_cancel] at this
  let P (i : ℕ) : ℤ := p.site (spliceFace (-(m * (l / X.α))) (l / X.α) i)
  have hcut : ∀ i ≤ m, siteOn X 0 (m * l) w.2 p.word p.finish p.start p.reward (i * l) false
      (P i) := by
    intro i hi
    have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
    have h0 : 0 ≤ (m:ℝ) * l - i * l := by
      rw [← sub_mul]
      exact mul_nonneg (by linarith) hl.le
    have hle : X.physical (m * l - i * l) ≤ X.physical (m * l) := by
      rw [← NNReal.coe_le_coe, physical_real X h0, physical_real X hml]
      exact div_le_div_of_nonneg_right (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hl.le])
        hα.le
    have g := site_cut hc hn hle hp'
    have e : -(X.physical (m * l - i * l) : ℝ) = -(m * (l / X.α)) + i * (l / X.α) := by
      rw [physical_real X h0]
      ring
    rw [e] at g
    change Cell.modOrdCut (X.N w.2) (Cell.marks (X.B w.2)) (X.physical 0) (X.physical (0 + m * l))
      _ _ _ _ (X.physical (0 + m * l - i * l)) _
    rw [zero_add, physical_zero]
    exact g
  have hroute : pathOn X 0 (m * l) w.2 p.word p.finish p.start p.reward := by
    have g : (p.word, p.finish, p.reward) ∈ Graphical.routes (X.N w.2) (Cell.marks (X.B w.2)) 0
        (X.physical (m * l)) p.start := by
      rw [← (passageAgreement (X.N w.2) hn (X.B w.2) (Cell.stored X.N X.B w.1) 0 _ zero_le
        p.start).1]
      exact ⟨p, hp', rfl, rfl⟩
    unfold pathOn
    rw [zero_add, physical_zero]
    exact g
  have hs' : |(p.start:ℝ)| ≤ R := by simpa [siteWindow] using hs
  have key := hw _ _ _ _ hroute (hF _ hs') (fun _ => false) P hcut
  have hcost : pathCost X (m * l) p.reward / A = p.cost (filmSpeed X) / (A / X.d) := by
    have hdur : p.duration = m * l / X.α := by
      rw [History.duration, hp.2.1, hp.2.2]
      change -(m * (l / (X.α:ℝ))) + m * (l / X.α) - -(m * (l / (X.α:ℝ))) = _
      ring
    rw [← cost_scaled X, History.cost, hdur]
    field_simp
  rw [hcost] at key
  have hj : ∀ j ∈ Finset.range m, jumpSize (twinBins (-(m * (l / X.α))) (l / X.α) (A ^ 2) p) j ≤
      |(P (j+1):ℝ) - P j| / A ^ 2 + 1 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have g := bin_change (W := A ^ 2) h₂ hW hj'
    have hfin : (splicePanel p (-(m * (l / X.α))) (l / X.α) j).finish = P (j+1) := by
      have hwin : p.Within (spliceFace (-(m * (l / X.α))) (l / X.α) j)
          (spliceFace (-(m * (l / X.α))) (l / X.α) (j+1)) := by
        refine ⟨?_, spliceFace_mono _ hT.le (Nat.le_succ j), ?_⟩
        · rw [hp.2.1, ← spliceFace_zero _ (l / X.α)]
          exact spliceFace_mono _ hT.le (Nat.zero_le j)
        · rw [hp.2.2]
          exact spliceFace_mono _ hT.le hj'
      exact (splice_restrict hc hp.1 (.inl rfl) (.inl rfl) hwin).2.2
    rw [History.displacement, Int.cast_sub, hfin] at g
    exact g
  have hv := Finset.sum_le_sum hj
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hv
  change variation m _ ≤ _ at hv
  rw [mul_comm (4:ℝ), ← div_div] at key
  linarith

/-- The bins of the starts. -/
lemma start_bins {A K R : ℝ} {m : ℕ} (hA : 0 < A) (hK : 0 ≤ K) (hm : 1 ≤ m)
    (hR : R ≤ K * (m * A ^ 2)) : ∃ F : Finset ℝ, (F.card : ℝ) ≤ 3 * (K + 1) * m ∧
      ∀ y : ℤ, |(y:ℝ)| ≤ R → ∃ c ∈ F, c ≤ y ∧ (y:ℝ) ≤ c + A ^ 2 := by
  classical
  have hW : 0 < A ^ 2 := by positivity
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨(grid (K * m + 1)).image fun i : ℤ => (i:ℝ) * A ^ 2, ?_, fun y hy => ?_⟩
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ((grid_card ?_).trans ?_)
    · linarith [mul_nonneg hK (zero_le_one.trans hm')]
    · linarith
  · refine ⟨_, Finset.mem_image_of_mem _ (grid_cover (B := K * m + 1) hW (x := (y:ℝ)) ?_).1, ?_, ?_⟩
    · rw [add_sub_cancel_right, mul_assoc]
      exact hy.trans hR
    · exact (le_div_iff₀ hW).1 (Int.floor_le _)
    · have := (div_lt_iff₀ hW).1 (Int.lt_floor_add_one ((y:ℝ) / A ^ 2))
      linarith

end TetrominoDeposition.Mix.Interior
