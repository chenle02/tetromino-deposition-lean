/- Le Chen. P:sh-chord B3. A fast box and a fresh connection give a tilted competitor. -/
module

public import TetrominoDeposition.Sh.ChordEdge.NearTarget
public import TetrominoDeposition.Sh.ChordEdge.Near.PartnerBox
public import TetrominoDeposition.Sh.ChordEdge.Near.PartnerSplit
public import TetrominoDeposition.Cell.LegBound

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Near

open Graphical Cell

namespace Partner

lemma score {n : Counts} {m : Marks} (hn : good n) (hd : exactDepth n)
    {a d : Time} {s t v M L σ u A : ℝ} {y x q : ℤ}
    (hM : 0 < M) (hu : 0 ≤ u) (hy : 0 ≤ y) (hx : (1-σ)*s ≤ (x:ℝ)-y)
    (hq : passage n m 0 a x y = ↑q) (hA : A = ((q:ℝ)-s*v)/M)
    (hj : resumeAt a (n,m) ∈ Chord.connectsAt d y 0 (t*v-L)) :
    (s+t)*v + M*A - L + u*((1-σ)*s) ≤ lineScore n m 0 (initialWindow (a+d)) .output u := by
  obtain ⟨k,hk,hk'⟩ := (Chord.connects_after hn m a d y 0 (t*v-L)).mp hj
  have h₁ : leg n m 0 a x y u ((q:ℝ)+u*((x:ℝ)-y)) := ⟨q,hq.ge,rfl⟩
  have h₂ : leg n m a (a+d) y 0 u ((k:ℝ)+u*((y:ℝ)-(0:ℤ))) :=
    ⟨k,best_weight hn le_self_add hk,rfl⟩
  have h₃ := leg.join hn bot_le le_self_add h₁ h₂
  refine le_trans ?_ (leg.to_output (v := initialWindow (a+d)) h₃ hn hd)
  have h₄ : M*A = (q:ℝ)-s*v := by rw [hA,mul_div_cancel₀ _ hM.ne']
  have hy' : 0 ≤ (y:ℝ) := by exact_mod_cast hy
  push_cast
  linarith only [h₄,hk',mul_le_mul_of_nonneg_left hx hu,mul_nonneg hu hy']

end Partner

/-- At the physical cut the early record determines the maximizing outputs.
Failure of all fresh connections costs at most η on every nonempty section.
The other η accounts for the clipped value of the box. -/
lemma partner {μ : Measure Mark} [IsProbabilityMeasure μ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Marks}
    (hμ : 0 < chordClock μ) (hc : Inputs μ P N B) {s t v M L ρ σ b η : ℝ} {z : ℤ}
    (hs : 0 < s) (ht : 0 < t) (hM : 0 < M) (hz : 0 ≤ z)
    (hbox : ∀ᵐ ω ∂P, IsGreatest (offers (N ω) (B ω) (chordTime μ s) v M s ρ σ b z)
      (box μ N B v M s ρ σ b z ω))
    (hm : P.real {ω | box μ N B v M s ρ σ b z ω = -b} ≤ η)
    (hj : ∀ x ∈ Set.Icc z (z + (⌊ρ*s⌋₊ : ℤ)), AtLeast P (1-η) fun ω =>
      ∃ q : ℤ, Cell.passage (N ω) (B ω) 0 (chordTime μ t) x 0 = ↑q ∧ t*v - L ≤ q)
    (hη : 0 < η) (u : ℝ) (hu : 0 ≤ u) :
    ∃ E : Set Ω, MeasurableSet E ∧ P.real E ≤ 2*η ∧ ∀ᵐ ω ∂P, ω ∉ E →
      (s+t)*v + M * box μ N B v M s ρ σ b z ω - L + u*((1-σ)*s) ≤
        chordScore μ N B (s+t) u 0 ω := by
  let a := chordTime μ s
  let d := chordTime μ t
  let A := Partner.best a v M s ρ σ b z
  let D (y : Partner.Outputs s ρ z) := Chord.connectsAt d y 0 (t*v-L)
  have hmiss : P.real {ω | ¬ ∃ i, atCut a (recordOf N B ω) ∈ A i} ≤ η := by
    refine le_trans ?_ hm
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [search_event hc.1,hbox] with ω hn hg h
    exact of_not_not fun hne => h (Partner.best_exists hn.1 hg hne)
  obtain ⟨E,hE,he,hok⟩ := Partner.split hc a A D (Partner.best_meas a v M s ρ σ b z)
    (fun y => Chord.connects_meas d y 0 (t*v-L)) hmiss
    (fun y => Partner.future hc (hj y y.2)) hη
  refine ⟨E,hE,he,?_⟩
  filter_upwards [search_event hc.1,hbox] with ω hn hg hω
  obtain ⟨y,hy,hj'⟩ := hok ω hω
  obtain ⟨x,q,hx,hq,hA⟩ := (Partner.best_iff hn.1 hg y).mp hy
  have hadd : chordTime μ (s+t) = a+d := by
    unfold a d chordTime
    rw [add_div,Real.toNNReal_add (div_nonneg hs.le hμ.le) (div_nonneg ht.le hμ.le)]
  rw [chordScore,hadd]
  exact Partner.score hn.1 hn.2 hM hu (hz.trans y.2.1) hx hq hA hj'

end TetrominoDeposition.Sh.ChordEdge.Near
