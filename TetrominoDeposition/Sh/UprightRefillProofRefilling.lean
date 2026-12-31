/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Every filling of the same departure clocks gives
the same translated launches. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofRegion

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.Films

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ Copies RecordZ)
open Cell.Chord (Film frames flags)
variable {μ : Measure Film} [IsProbabilityMeasure μ]
  {X Y Z : AxisZ} {m f n : Counts} {Q : Box} {s : ℝ} {z : ℤ}

lemma disjoint (h : Safe X Y) {t : ℝ} {i k : Cell.Tag} (hx : Launch X t i)
    (hy : Launch Y t k) : False := by
  by_cases ht : 0 < t
  · simp only [Launch,ite_eq_left ht] at hx hy
    exact h.1.2.2 _ _ _ hx hy
  · simp only [Launch,ite_eq_right ht] at hx hy
    exact h.2.2.2 _ _ _ hx hy

lemma fresh (h : Safe X Y) (hm : good m) (hf : good f)
    (hx : Sees s z m X) (hy : Sees s z f Y) (Q : Box) : Q.Fresh m f := by
  refine ⟨hf,fun x y t _ ha hb => ?_⟩
  exact disjoint h ((hx.launch hm.1 t (y-z) true).mpr ⟨by simpa using hb,rfl⟩)
    ((hy.launch hf.1 t (x-z) true).mpr ⟨by simpa using ha,rfl⟩)

structure Patch (Q : Box) (s : ℝ) (z : ℤ) (X Y : AxisZ) : Prop where
  safe : Safe X Y
  first : Silent Q s X
  second : Silent Q s Y
  seen : ∃ n, good n ∧ Sees s z n (filled Q s z X Y)

lemma patch_ae (hm : MarkedClocks 1 μ frames flags) (Q : Box) (s : ℝ) (z : ℤ) :
    ∀ᵐ w ∂(μ.prod μ).prod (μ.prod μ), Patch Q s z (read w.1) (read w.2) := by
  obtain ⟨Φ,hΦ,he⟩ := filmSwapSupply _ μ hm (lo Q s) (hi Q s) (sites Q z)
  filter_upwards [safe_ae hm,Measure.quasiMeasurePreserving_fst.ae (silent_ae hm Q s),
    Measure.quasiMeasurePreserving_snd.ae (silent_ae hm Q s),he,
    hΦ.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae
      (unshift hm s z))] with w hw h1 h2 h3 h4
  refine ⟨hw,h1,h2,?_⟩
  change ∃ n, good n ∧ Sees s z n (axes (Φ w)).1 at h4
  rw [h3] at h4
  exact h4

lemma Patch.filling (h : Patch Q s z X Y) (hr : 0 ≤ Q.r) (hm : good m) (hf : good f)
    (hx : Sees s z m X) (hy : Sees s z f Y) :
    Q.Fresh m f ∧ (∃ n, Q.Filled m f n) ∧
      ∀ n, Q.Filled m f n → Sees s z n (filled Q s z X Y) := by
  obtain ⟨n,hn,hu⟩ := h.seen
  have H : Q.Filled m f n := by
    refine ⟨hn,fun x t => ?_⟩
    obtain ⟨i,rfl⟩ : ∃ i, x = i+z := ⟨x-z,by omega⟩
    have hle : lo Q s ≤ hi Q s := by unfold lo hi; linarith
    have ha := closed hle (sites Q z) h.safe h.first h.second (-(t:ℝ)+s) (i,true)
    change Launch (filled Q s z X Y) _ _ ↔ _ at ha
    rw [hu.launch hn.1,hx.launch hm.1,hy.launch hf.1] at ha
    simp only [and_true] at ha
    rw [region Q s]
    split <;> rename_i hcase <;> simp only [hcase, ↓reduceIte] at ha <;> exact ha
  refine ⟨fresh h.safe hm hf hx hy Q,⟨n,H⟩,fun n' hn' => hu.same hn.1 hn'.1.1 ?_⟩
  exact fun i t => (H.2 i t).trans (hn'.2 i t).symm

lemma swap_ae (hm : MarkedClocks 1 μ frames flags) (Q : Box) (s : ℝ) (z : ℤ)
    {G : Set Copies} (hg : ∀ᵐ w ∂(μ.prod μ).prod (μ.prod μ), axes w ∈ G) :
    ∀ᵐ w ∂(μ.prod μ).prod (μ.prod μ), exchange Q s z (axes w) ∈ G := by
  obtain ⟨Φ,hΦ,he⟩ := filmSwapSupply _ μ hm (lo Q s) (hi Q s) (sites Q z)
  filter_upwards [he,hΦ.quasiMeasurePreserving.ae hg] with w hw h
  rw [hw] at h
  exact h

end TetrominoDeposition.Sh.Upright.Refill.Films
