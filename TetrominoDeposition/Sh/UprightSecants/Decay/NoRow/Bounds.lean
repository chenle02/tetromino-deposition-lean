/-
Le Chen. I4b, following SQ1 Q5d(c). Full-duration tails and stationary comparisons.
Adapted from this project’s Ages modules, GapSetup, GapRow, FlatTerminal. Adapted from
Sh/Decay/NoRow/Bounds.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof

open Graphical Cell
open Ages (repin)
open Speed (grad)

universe v

namespace Diagram

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ}

lemma success_iff (X : Diagram Ω) (t : Time) (q : ℝ) (x y : ℤ) (ω : Ω) :
    ω ∈ X.success 0 t 0 q x y ↔
      ↑((t : ℝ)*X.speed 0-q) ≤ best (3/4) (X.N ω) full 0 t x y := by
  simp only [success,mem_ofPred_eq,HasScore,slabWeight,slab_zero,physical_coe,
    initialWindow,zero_mul,add_zero]
  cases best (3/4) (X.N ω) full 0 t x y <;> simp

lemma setup (X : Diagram Ω) {g : ℝ → ℝ} {L : Time → ℝ} (hi : Inputs.{v})
    (hs : Scaled.{v} g L ν cap X.heights X.tilts) : Nonempty (X.GapSetup ν cap) := by
  obtain ⟨hm,hp,hg,_,hcap,τ,C,c,ζ,hC,hc,hζ,he,hr,hτ,ha⟩ := hs
  obtain ⟨hs',hmad⟩ := hm Ω X.law X.N X.clocks
  obtain ⟨hd,hb⟩ := ha Ω X.law X.N X.clocks
  have hsp : X.speed = g := hs'
  rw [← hsp] at hg hd hb
  have hk : X.KernelInput := ⟨Anchor.anchorReader.2 Ω X.law X.N X.clocks⟩
  have hl : LineInput.{v} := ⟨⟨Anchor.anchorLaws,Anchor.anchorRestart⟩,hi⟩
  let := hp.1
  let D := max C (2*|X.speed 0|)
  have hD : C ≤ D := le_max_left _ _
  refine ⟨⟨c,C,ζ,C,c,D,hc,hC,hζ,hC,hc,hC.trans_le hD,hl,hk,?_,?_,?_,?_,?_,?_,?_,
    ⟨hp.1,hp.2.1⟩,X.invariant hp hg⟩⟩
  · exact fun ht => (he _ (X.physical_one ht)).2.1
  · exact fun ht => (he _ (X.physical_one ht)).2.2.2.1.1.2.trans hcap.2
  · intro t ht
    have hu := (he _ (X.physical_one ht)).2.2.1.1
      (mem_image_of_mem _ (show (1:Time) ∈ Icc 1 (X.physical t) from ⟨le_rfl,X.physical_one ht⟩))
    have hl' : 0 ≤ L 1 := by
      rw [← hmad]
      exact integral_nonneg fun _ => abs_nonneg _
    simp only [X.physical_real (zero_le_one.trans ht),NNReal.coe_one,div_one] at hu
    exact (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans ht) _)
      (le_add_of_nonneg_right hl')).trans hu
  · intro t ht z hz
    obtain ⟨hu,hl',_⟩ := (hd _ (X.physical_one ht)).1 z hz
    rw [neg_mul]
    refine ⟨fun J hJ => le_trans (measureReal_mono ?_) (hu J hJ),?_⟩
    · rintro ω ⟨y,hy,x,_,⟨k,hk',rfl⟩,hq⟩
      refine ⟨_,le_rfl,y,hy,x,k,?_,?_⟩
      · rw [tsub_self]
        simpa only [slabWeight,X.slab_zero,initialWindow] using hk'
      · rw [X.physical_real (zero_le_one.trans ht)]
        simp only [zero_mul,add_zero] at hq
        exact hq
    · have h' := hl' _ le_rfl
      rw [X.physical_real (zero_le_one.trans ht)] at h'
      rw [score_zero]
      exact h'
  · intro t ht
    let s := τ (X.physical t)
    have hs := hτ _ (X.physical_one ht)
    rw [X.physical_real (zero_le_one.trans ht)] at hs
    refine ⟨s,⟨s.2,hs⟩,fun x hx => ?_⟩
    have hf := (hd _ (X.physical_one ht)).2 x hx
    have hnull := ((X.past_sees hl le_rfl s.2 (zero_add _).le).test hk le_rfl s.2 0 x 0
      (fun q => (s:ℝ)*X.speed 0-C*X.height t ≤ q)).nullSet (X.clock_cut hl s).1
    have heq : (X.success 0 s 0 (C*X.height t) x 0)ᶜ =
        {ω | best (3/4) (X.N ω) full 0 s x 0 < ↑((s : ℝ)*X.speed 0-C*X.height t)} := by
      ext ω
      rw [mem_compl_iff,X.success_iff,not_le]
      rfl
    change X.law.real {ω | best (3/4) (X.N ω) full 0 s x 0 <
      ↑((s:ℝ)*X.speed 0-C*X.height t)} ≤ 1/4 at hf
    change NullMeasurableSet (X.success 0 s 0 (C*X.height t) x 0) X.law at hnull
    rw [← heq,probReal_compl_eq_one_sub₀ hnull] at hf
    linarith only [hf]
  · intro t ht T hT
    obtain ⟨h1,h2,_,h3,_⟩ := hr _ _ (X.physical_one ht) (X.physical_mono hT)
    rw [X.physical_real (zero_le_one.trans ht),X.physical_real (zero_le_one.trans (ht.trans hT))]
      at h1 h2 h3
    exact ⟨h1,h2,h3⟩
  refine ⟨?_,fun _ ht => (X.short_bound hp hg hk ht).trans (le_max_right _ _),?_⟩
  · intro t ht z hz
    have hx := ((hd _ (X.physical_one ht)).1 z hz).2.2
    rw [neg_mul]
    refine le_trans (measureReal_mono ?_) (hx.trans (mul_le_mul_of_nonneg_right hD
      (Real.exp_pos _).le))
    obtain ⟨hu,hv,_⟩ := he _ (X.physical_one ht)
    have hw : 0 ≤ X.width t := div_nonneg (zero_le_one.trans hu) hv.le
    rintro ω ⟨cs,x,hm',k,hk',hi'⟩
    exact ⟨cs,x,hm',k,hk',(mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD (zero_le_one.trans hz)) hw).trans_lt hi'⟩
  · intro t ht
    have hp' := hb _ (X.physical_one ht)
    dsimp only at hp'
    rw [X.physical_real (zero_le_one.trans ht)] at hp'
    obtain ⟨hu,hv,_⟩ := he _ (X.physical_one ht)
    have hu' := zero_le_one.trans hu
    refine ⟨fun m => (hp'.1 m).trans (mul_le_mul_of_nonneg_right hD
      (add_nonneg hu' (mul_nonneg (abs_nonneg _) hv.le))),?_,
      hp'.2.2.trans (mul_le_mul_of_nonneg_right hD hv.le)⟩
    refine Eq.trans_le (integral_congr_ae ?_) (hp'.2.1.trans (mul_le_mul_of_nonneg_right hD hu'))
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp.2.1] with z hz
    simp only [current,evolve,show z.1 0 = 0 from hz,sub_zero]

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
