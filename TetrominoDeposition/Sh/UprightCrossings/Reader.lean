/-
Le Chen. T:sh-order, I13e–g. D3. Joint success test for clocks and prescribed lines, with
slack at the cheapness cutoff. Book, Chapter 20. Adapts Sh.AnchorCrossings.Reader.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.ReaderTests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing.Reader

open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds)

variable {q : Strip} {k : ℕ} {e σ H : ℝ}

/-- The two endpoint errors fit both the time margin and the smaller
of the two cost margins. No condition on the sign of the speed. -/
private lemma tolerance (he : 0 < e) (hr : 0 < q.r) (hB : 0 < q.S.B q.r) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ e/2*q.r ∧
      |q.v| * (2*ε) ≤ q.S.B q.r ∧ |q.v| * (2*ε) ≤ e/2*q.S.B q.r := by
  let M := min (q.S.B q.r) (e/2*q.S.B q.r)
  have hM : 0 < M := lt_min hB (by positivity)
  let ε := min (e/2*q.r) (M/(2*(|q.v|+1)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have h₁ : ε * (2*(|q.v|+1)) ≤ M :=
    (le_div_iff₀ (by positivity : 0 < 2*(|q.v|+1))).mp (min_le_right _ _)
  have h₂ : |q.v| * (2*ε) ≤ M := by linarith only [h₁,hε]
  exact ⟨ε,hε,min_le_left _ _,h₂.trans (min_le_left _ _),h₂.trans (min_le_right _ _)⟩

private lemma extended_cost {p r : History} {ε : ℝ}
    (hl : r.first ≤ p.first) (hr : p.last ≤ r.last)
    (ht : time p.first - ε ≤ time r.first) (ht' : time r.last ≤ time p.last + ε)
    (hs : r.steps = p.steps) :
    cost q.v r ≤ cost q.v p + |q.v| * (2*ε) := by
  have hd : 0 ≤ r.duration - p.duration :=
    sub_nonneg.mpr (sub_le_sub (ordered_time hr) (ordered_time hl))
  have he : r.duration - p.duration ≤ 2*ε := by
    unfold History.duration
    linarith only [ht,ht']
  calc
    cost q.v r = cost q.v p + q.v * (r.duration - p.duration) := by
      simp only [cost,Upright.pay,Bar.historyReward,hs]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul (le_abs_self q.v) he hd (abs_nonneg _))

private lemma read_success {X Y : Clock} {l : Fin k → Datum}
    (he : 0 < e) (hr : 0 < q.r) (hB : 0 < q.S.B q.r)
    (h₁ : ∀ n, crosses q (l n) (e/2) σ Y)
    (h₂ : guard q l (e/2) σ (H+1) (newPts X Y) Y) :
    q.succeeds l e σ H (newPts X Y) Y.1 := by
  have he' : e/2 ≤ e := by linarith
  constructor
  · intro n
    obtain ⟨p,hp,hl,hf,ht,hc⟩ := h₁ n
    exact ⟨p,hp,hl,hf,fun c h => (ht c h).trans he',
      hc.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl he') hB.le)⟩
  intro p hp hi hu hc
  obtain ⟨ε,hε,hε₁,hε₂,hε₃⟩ := tolerance he hr hB
  obtain ⟨i,j,r,hv,hs,hl,hl',ht,ht',hy,hsteps⟩ := outward Y.2 hε hp hi
  have hd := extended_cost (q := q) hl hl' ht ht' hsteps
  have hu' : uses (newPts X Y) r := by
    simpa only [uses,History.Uses,hsteps] using hu
  have hc' : cost q.v r ≤ (-σ+(H+1))*q.S.B q.r := by
    linarith only [hd,hε₂,hc]
  obtain ⟨ha,hb,n,hn,hn'⟩ := h₂ i j r hv hs hu' hc'
  refine ⟨by linarith only [ha,ht,hε₁],by linarith only [hb,ht',hε₁],n,?_,?_⟩
  · intro c h
    have hc₀ := hn c ⟨h.1,hl.trans h.2.1,h.2.2.trans hl'⟩
    have hsite : r.site c = p.site c := by simp only [History.site,History.word,hsteps,hy]
    rw [hsite] at hc₀
    exact hc₀.trans he'
  · linarith only [hn',hd,hε₃]

end TetrominoDeposition.Sh.Upright.Crossing.Reader

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells.Lines (Clock Datum Adds)
open Reader

/-- A measurable test in the old and new clocks and the entire line list.
It accepts every tighter success and certifies the requested one. -/
theorem Strip.success_reader (q : Strip) (k : ℕ) (e σ H : ℝ)
    (he : 0 < e) (hr : 0 < q.r) (hB : 0 < q.S.B q.r) :
    ∃ A : Set (Clock × Clock × (Fin k → Datum)), MeasurableSet A ∧
      ∀ (X Y : Clock) (l : Fin k → Datum) (U : Points), Adds U X Y →
        (q.succeeds l (e/2) σ (H+1) U Y.1 → (X,Y,l) ∈ A) ∧
        ((X,Y,l) ∈ A → q.succeeds l e σ H U Y.1) := by
  refine ⟨{w | (∀ n, crosses q (w.2.2 n) (e/2) σ w.2.1) ∧
    guard q w.2.2 (e/2) σ (H+1) (newPts w.1 w.2.1) w.2.1},
    (Graphical.test_forall fun n => crosses_meas q n (e/2) σ).inter
      (guard_meas q (e/2) σ (H+1)),?_⟩
  intro X Y l U hu
  rw [← newPts_eq hu]
  exact ⟨fun h => ⟨h.1,fun _ _ p hp => h.2 p hp.1⟩,
    fun h => read_success he hr hB h.1 h.2⟩

end TetrominoDeposition.Sh.Upright.Crossing
