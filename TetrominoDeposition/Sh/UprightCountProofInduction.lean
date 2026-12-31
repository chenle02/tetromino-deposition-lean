/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. Conditional moment induction on a fixed
probability space. Adapted from Shells.Count.{ScaleChange,ScaleProof,Intersect,Induction}.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofScale
public import TetrominoDeposition.Shells.Count.Intersect

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

open Shells.Count (Room packCount)

section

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
  have mt := Count.tally_meas mg (fun c => (he c).1) z
  have mt' := Count.tally_meas (fun c => (hg c).1) (fun c => (he' c).1) z
  have h₁ := mH.inter ((he (z i)).1.inter (measurable_fst (mg (z i))))
  have h₂ := mH.inter (hf (z i)).1
  refine Count.law_change ho.pres d.action h₁ mT h₂ d.target (mt.pow_const p)
    ((mt'.add measurable_const).pow_const p) (d.density Y ν)
    (scale_attained ho hT ht) ?_ ?_
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae d.chance] with w hpos hm
    exact hpos (hi hm.2.2)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae d.effect] with w heff hm hsucc htop
  obtain ⟨b,L,h,hl,g⟩ := heff hsucc
  have hh := scale_effect (i := i) (y := w.2) hC hr hw move hp hext hH hg hsub he he' hf
    g hl hm ((hT (d.out (f w.1.1,w.1.2),w.2) g.new).mp htop)
  exact ⟨hh.1,pow_le_pow_left₀ bot_le hh.2 p⟩

end

section

universe u

variable {v N r B W C ξ K : ℝ} {p D : ℕ} {G G' : Centre → Set AxisZ}
  {I : Type} [Fintype I] {z : I → Centre} {i : I}

lemma scale_step {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → AxisZ} {μ : Measure AxisZ} [IsProbabilityMeasure μ] {A : ℝ≥0∞}
    (ho : Insertion.Original P f μ) (hc : ∀ X, RegularAxis X → Cutting X)
    (hC : 10 ≤ C) (_hk : 1 ≤ K) (hr : 0 < r) (hw : 2 ≤ W)
    (d : ∀ c, Draw P f μ v r B W C ξ K c) (hg : Tests μ r W ξ G')
    (hu : FixedUniform P f μ v r B W (K+6*C) p D A G')
    (move : ScaleMove v r B W C K) :
    FixedUniform P f μ v r B W C (p+1) D
      (Count.sumBound p A (2*ENNReal.ofReal K) (packCount C D)) (fun z => (d z).G ∩ G' z) := by
  intro Y _ ν _ N a ha
  let G (c) := (d c).G ∩ G' c
  have mg (c) : MeasurableSet (G c) := (d c).meas.inter (hg c).1
  have hsub (c) : G c ⊆ G' c := inter_subset_right
  obtain ⟨E,he⟩ := reads_evidence ha hc v N r B W C
  obtain ⟨E',he',hprev⟩ := hu Y ν N a ha
  obtain ⟨F,hf⟩ := reads_after ha N r B W C
  refine ⟨E,he,?_⟩
  intro I _ z hp hext ht
  have hm := scale_after_bound (ν := ν) (a := a) (F := F) (B := B) ho hC hr hw hp hf
  refine Count.moment_step mg (fun c => (he c).1) (fun c => (hg c).1)
    (fun c => (he' c).1) (fun c => (hf c).1) hm (hprev I z hp hext ht) ?_
  intro H mH hH i
  exact scale_change ho ha hC hr hw move hp hext ht hg hsub he he' hf mg H mH hH i
    (d (z i)) inter_subset_left p

end

section

open Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {μ : Measure AxisZ} [IsProbabilityMeasure μ]
  {S : Scales} {v : ℝ → ℝ} {r W C K ξ : ℝ}

lemma uniform_zero (P : Measure Ω) (f : Ω → AxisZ) (μ : Measure AxisZ)
    [IsProbabilityMeasure μ] (hc : ∀ X, RegularAxis X → Cutting X)
    (v r B W C : ℝ) (D : ℕ) :
    FixedUniform P f μ v r B W C 0 D 1 (fun _ => univ) := by
  intro Y _ ν _ N a ha
  obtain ⟨E,he⟩ := reads_evidence ha hc v N r B W C
  exact ⟨E,he,fun _ _ z _ _ _ => Count.moment_zero _ _ _ _ _ z⟩

end

section

open Variables (Scales)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {μ : Measure AxisZ} [IsProbabilityMeasure μ]
  {S : Scales} {v : ℝ → ℝ} {r W C K ξ : ℝ}

lemma estimate_fixed (ho : Insertion.Original P f μ) (hc : ∀ X, RegularAxis X → Cutting X)
    (draws : ∀ C ξ : ℝ, 10 ≤ C → 0 < ξ →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r : ℝ in atTop, 0 < r ∧ 2 ≤ S.W r ∧
        ∀ z, Nonempty (Draw P f μ (v 0) r (S.B r) (S.W r) C ξ K z)) :
    FixedEstimate P f μ S (v 0) := by
  classical
  intro C hC p hp
  clear hp
  induction p generalizing C with
  | zero =>
    intro ξ hξ
    refine ⟨fun _ _ => univ,fun D => ⟨1,ENNReal.one_lt_top,Eventually.of_forall fun r =>
      ⟨fun _ => ⟨MeasurableSet.univ,fun _ _ _ _ _ => rfl,?_⟩,
        uniform_zero P f μ hc _ _ _ _ _ D⟩⟩⟩
    rw [probReal_univ]
    exact sub_le_self _ hξ.le
  | succ p ih =>
    intro ξ hξ
    have hhalf := half_pos hξ
    obtain ⟨K,hK,hdraw⟩ := draws C (ξ/2) hC hhalf
    obtain ⟨G,hG⟩ := ih (K+6*C) (by linarith only [hK,hC]) (ξ/2) hhalf
    let T (r : ℝ) := ∀ z, Draw P f μ (v 0) r (S.B r) (S.W r) C (ξ/2) K z
    let F (r : ℝ) (z : Centre) : Set AxisZ :=
      if h : Nonempty (T r) then (Classical.choice h z).G ∩ G r z else univ
    refine ⟨F,fun D => ?_⟩
    obtain ⟨A,hA,hprev⟩ := hG D
    refine ⟨Count.sumBound p A (2*ENNReal.ofReal K) (packCount C D),
      Count.sumBound_lt_top p hA (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) _,?_⟩
    filter_upwards [hdraw,hprev] with r hd hp
    obtain ⟨hr,hw,hd⟩ := hd
    have ht : Nonempty (T r) := ⟨fun z => Classical.choice (hd z)⟩
    let d := Classical.choice ht
    have he : F r = fun z => (d z).G ∩ G r z :=
      funext fun z => dite_eq_left ht
    rw [he]
    exact ⟨Count.intersect_tests (fun z => ⟨(d z).meas,(d z).inside,(d z).prob⟩) hp.1,
      scale_step ho hc hC hK hr hw d hp.1 hp.2 (fun g => move_evidence hK g)⟩

end

end TetrominoDeposition.Sh.Upright.Counting
