/- Le Chen. R4. Nested tests. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Refill.FailurePair
public import TetrominoDeposition.Sh.AnchorInteriorTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Refill.Box
open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v

open AnchorCylinder

variable {Q R : Box} {n m : Counts} {p : Bool → History} {q q' : History}
  {J : Bool} {σ γ w : ℝ}

lemma retained_of_near (hn : good n) (hW : 0 < Q.W) (hb : 0 < Q.B) (hγ : 2*γ ≤ σ)
    (hq : Q.d.nearWinner n (listOf Q.d J) (2*γ*Q.B) q)
    (hc : confined Q.d q Q.b.1 (6*Q.r) Q.b.2 ((Q.D-1)*Q.W)) :
    Retained Q n J (σ*Q.B) q := by
  obtain ⟨hp,a,ha,_,h⟩ := hq
  refine ⟨⟨a,⟨hp,ha,fun c hx => (hc c hx).trans ?_⟩,?_⟩,hc⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hW.le
  intro f b hf
  have hmax : b ≤ Vacancy.maximum n Q.d.T (listOf Q.d J) :=
    le_csSup (totals_finite hn _ _ _).bddAbove ⟨f,hf.1,hf.2.1⟩
  exact (show b-a ≤ Vacancy.maximum n Q.d.T (listOf Q.d J)-a by linarith).trans (h.trans (mul_le_mul_of_nonneg_right hγ hb.le))

lemma evidence.not_pass {side : Bool} (h : Q.evidence R w q q' side) :
    ¬ AnchorCylinder.Pass Q (w/20) q q' := by
  intro hp
  rcases h with ⟨z,hz,hz',h⟩ | ⟨c,hc,_,h⟩
  · obtain ⟨c,hm,ha⟩ := hp.2 z hz hz'
    exact (h c hm.1.1 ha).2 hm.2.2
  · exact not_lt_of_ge (hp.1 c hc) h

lemma Keep.fail {o : Cut} {L C₁ C₆ C₇ v D₀ δ : ℝ} {S : Scales}
    (hk : R.Keep m n C₆ C₇ p) (hd : R.d = Q.d)
    (ho : Q.Original o m v D₀ C₁ δ (w/40) p) (hw : Witness Q.d m o L p)
    (hn : good n) (hr : 0 < Q.r) (hW : 0 < Q.W) (hB : 0 < Q.B)
    (hb : Q.B = S.B Q.r) (hh : Q.W = S.W Q.r)
    (h₀ : D₀+4 ≤ Q.D) (h₁ : C₁+4 ≤ Q.D) (hD : 30 ≤ Q.D)
    (hy : |(o.2:ℝ)-R.b.2| ≤ Q.W) (h₆ : C₆*R.B ≤ γ*Q.B) (h₇ : C₇*R.W ≤ Q.W)
    (hs : 0 < R.r) (hg : 1000*R.r ≤ Q.r) (hδ : 8*R.r ≤ δ*Q.r)
    (ht : |o.1-R.b.1| ≤ R.r/8) (hγ : γ ≤ 1) (hσ : 2*γ ≤ σ)
    (h : ¬ Tests S Q.d m o Q.r D₀ γ γ w) : Fail Q n σ (w/20) := by
  obtain ⟨J,u,z,side,hu,hz,hu',hz',he⟩ := failed_pair ho hs hg hδ ht hγ hb hB hh h
  obtain ⟨f,hf,hf',hf''⟩ := hk.range hd ho hw hr hW h₀ h₁ hD hy h₆ h₇ hu hu' side
  obtain ⟨g,hg,hg',hg''⟩ := hk.range hd ho hw hr hW h₀ h₁ hD hy h₆ h₇ hz hz' side
  exact ⟨J,f,g,retained_of_near hn hW hB hσ hf hf',retained_of_near hn hW hB hσ hg hg',
    (he.preserve hr hf'' hg'').not_pass⟩

end TetrominoDeposition.Sh.Refill.Box
