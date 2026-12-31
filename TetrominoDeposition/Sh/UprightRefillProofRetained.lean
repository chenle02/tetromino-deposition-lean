/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. The two retained paths witness a common failure in
the larger cylinder. The argument adapts Sh.Refill.Retained. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofFailurePair

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Box

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
variable {Q R : Box} {n m : Counts} {p : Bool → History} {q q' : History}
  {σ γ w : ℝ}

def close_inside (Q : Box) (w : ℝ) (q q' : History) : Prop :=
  (∀ c, band Q.d Q.b.1 (4.5*Q.r) c → |(q.site c:ℝ)-q'.site c| ≤ w*Q.W) ∧
    ∀ z, Q.b.1-4.5*Q.r ≤ z → z+Q.r/100 ≤ Q.b.1+4.5*Q.r →
      ∃ c, IsLayer none c ∧ age Q.d c ∈ Ioo z (z+Q.r/100) ∧ q.site c = q'.site c

def Fails (Q : Box) (n : Counts) (σ w : ℝ) : Prop :=
  ∃ J q q', Q.d.near n J (σ*Q.B) q ∧ Q.d.near n J (σ*Q.B) q' ∧
    confined Q.d q Q.b.1 (6*Q.r) Q.b.2 ((Q.D-1)*Q.W) ∧
    confined Q.d q' Q.b.1 (6*Q.r) Q.b.2 ((Q.D-1)*Q.W) ∧ ¬ Q.close_inside w q q'

lemma evidence.not_pass {side : Bool} (h : Q.evidence R w q q' side) :
    ¬ Q.close_inside (w/20) q q' := by
  intro hp
  rcases h with ⟨z,hz,hz',h⟩ | ⟨c,hc,_,h⟩
  · obtain ⟨c,hm,ha,he⟩ := hp.2 z hz hz'
    exact (h c hm ha).2 he
  · exact not_lt_of_ge (hp.1 c hc) h

lemma Keep.fail {o : Cut} {L C₁ C₆ C₇ v D₀ δ : ℝ} {S : Scales}
    (hk : R.Keep m n C₆ C₇ p) (hd : R.d = Q.d)
    (ho : Q.Original o m v D₀ C₁ δ (w/40) p) (hw : WitnessPair Q.d m o L p)
    (hr : 0 < Q.r) (hW : 0 < Q.W) (hB : 0 < Q.B)
    (hb : Q.B = S.B Q.r) (hh : Q.W = S.W Q.r)
    (h₀ : D₀+4 ≤ Q.D) (h₁ : C₁+4 ≤ Q.D) (hD : 30 ≤ Q.D)
    (hy : |(o.2:ℝ)-R.b.2| ≤ Q.W) (h₆ : C₆*R.B ≤ γ*Q.B) (h₇ : C₇*R.W ≤ Q.W)
    (hs : 0 < R.r) (hg : 1000*R.r ≤ Q.r) (hδ : 8*R.r ≤ δ*Q.r)
    (ht : |o.1-R.b.1| ≤ R.r/8) (hγ : γ ≤ 1) (hσ : 2*γ ≤ σ)
    (h : ¬ Tests S Q.d m o Q.r D₀ γ γ w) : Fails Q n σ (w/20) := by
  obtain ⟨J,u,z,side,hu,hz,hu',hz',he⟩ := failed_pair ho hs hg hδ ht hγ hb hB hh h
  obtain ⟨f,hf,hf',hf''⟩ := hk.range hd ho hw hr hW h₀ h₁ hD hy h₆ h₇ hu hu' side
  obtain ⟨g,hg,hg',hg''⟩ := hk.range hd ho hw hr hW h₀ h₁ hD hy h₆ h₇ hz hz' side
  have hslack := mul_le_mul_of_nonneg_right hσ hB.le
  exact ⟨J,f,g,more hf hslack,more hg hslack,hf',hg',
    (he.preserve hr hf'' hg'').not_pass⟩

end TetrominoDeposition.Sh.Upright.Refill.Box
