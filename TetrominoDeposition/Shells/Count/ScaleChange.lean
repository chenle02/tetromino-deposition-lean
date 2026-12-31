/-
Le Chen. Compare one exterior-weighted summand to the previous power on the output. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ScaleBound
public import TetrominoDeposition.Shells.Count.LawProof
public import TetrominoDeposition.Shells.Count.SumProof
public import TetrominoDeposition.Shells.Count.ReadEvidence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
universe u

variable {v N r B W C ξ K : ℝ} {p D : ℕ} {G G' : Centre → Set AxisZ}
  {I : Type} [Fintype I] {z : I → Centre} {i : I}

variable {Ω Y : Type u} [MeasurableSpace Ω] [MeasurableSpace Y]
  {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → AxisZ} {μ : Measure AxisZ}
  {ν : Measure Y} [IsProbabilityMeasure ν] {a : AxisZ × Y → Rewards}
  {E E' F : Centre → Set (AxisZ × Y)}

lemma scale_change (ho : Insertion.Original P f μ) (ha : MeasurableRewards a)
    (hC : 10 ≤ C) (hr : 0 < r) (hw : 2 ≤ W) (move : ScaleMove v r B W C K)
    (hp : Packed N r W D z) (hext : Exterior r W z a)
    (ht : ∀ᵐ w ∂P.prod ν, Reached N (f w.1) (a (f w.1,w.2)))
    (hg : Tests μ r W ξ G') (hsub : ∀ c, G c ⊆ G' c)
    (he : ReadsEvidence v N r B W C a E) (he' : ReadsEvidence v N r B W (K+6*C) a E')
    (hf : ScaleAfter N r B W C a F) (mg : ∀ c, MeasurableSet (G c))
    (H : Set (AxisZ × Y)) (mH : MeasurableSet H) (hH : Exterior r W z (fun w => w ∈ H))
    (i : I) (d : Draw P f μ v r B W C ξ K (z i)) (hi : G (z i) ⊆ d.G) (p : ℕ) :
    (∫⁻ w, (H ∩ (E (z i) ∩ Prod.fst ⁻¹' G (z i))).indicator
        (fun w => tally G E z w ^ p) w ∂μ.prod ν) ≤
      (2*ENNReal.ofReal K) * ∫⁻ w, (H ∩ F (z i)).indicator
        (fun w => (tally G' E' z w + packCount C D)^p) w ∂μ.prod ν := by
  obtain ⟨T,mT,hT⟩ := reads_reached ha N
  have mt := tally_meas mg (fun c => (he c).1) z
  have mt' := tally_meas (fun c => (hg c).1) (fun c => (he' c).1) z
  have h₁ := mH.inter ((he (z i)).1.inter (measurable_fst (mg (z i))))
  have h₂ := mH.inter (hf (z i)).1
  refine law_change ho.pres d.action h₁ mT h₂ d.target (mt.pow_const p)
    ((mt'.add measurable_const).pow_const p) (d.density Y ν)
    (scale_attained ho hT ht) ?_ ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae d.chance] with w hpos hm
    exact hpos (hi hm.2.2)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae d.effect] with w heff hm hsucc htop
  obtain ⟨b,L,h,hl,g⟩ := heff hsucc
  have hh := scale_effect (i := i) (y := w.2) hC hr hw move hp hext hH hg hsub he he' hf
    g hl hm ((hT (d.out (f w.1.1,w.1.2),w.2) g.new).mp htop)
  exact ⟨hh.1,pow_le_pow_left₀ bot_le hh.2 p⟩

end TetrominoDeposition.Shells.Count
