/-
Le Chen. I4b, following SQ1 Q5d(c). Transport of rooted profiles and currents. Adapted
from this project’s Ages modules, StationaryEvolve, StationaryProfileInput,
StationaryProfileShift, StationaryProfileError, GapSlopeTimeLaw, GapSlopeTimeBound,
PrefixParameters. Adapted from Sh/Decay/NoRow/Evolution.lean for the upright bar (move reward
3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.NoRow.Setup
public import Mathlib.MeasureTheory.Integral.Prod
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
  {ω : Ω} {t : ℝ}

lemma evolve_output (_h : LineInput.{v}) (hn : good (X.N ω)) (_hd : exactDepth (X.N ω))
    (t : ℝ) (P : Profile ℝ) (y : ℤ) :
    (∀ i q, X.HasScore 0 t 0 i y ω q → P i + q ≤ X.evolve t P ω y) ∧
      ∃ i q, X.HasScore 0 t 0 i y ω q ∧ X.evolve t P ω y = P i + q := by
  simp only [HasScore,slabWeight,X.slab_zero,initialWindow,zero_mul,add_zero,exists_eq_right']
  exact UprightScales.run_best (3/4) full hn (s := 0) (t := X.physical t) bot_le P y

lemma stationary_inputs (hv : X.Invariant ν) (i : ℤ) :
    IdentDistrib
      (Prod.map (fun P => repin (shift i P))
        (fun ω => (shift i (X.N ω))))
      (Prod.map id X.N)
      (ν.prod X.law) (ν.prod X.law) := by
  have hp := (hv.1 i).2.2
  have hi := Anchor.shift_same X.clocks i
  have hid : AEMeasurable (id : Profile ℝ → Profile ℝ) ν := measurable_id.aemeasurable
  refine ⟨hp.aemeasurable.prodMap hi.aemeasurable_fst,hid.prodMap hi.aemeasurable_snd,?_⟩
  rw [← Measure.map_prod_map_of_aemeasurable _ _ hp.aemeasurable hi.aemeasurable_fst,
    ← Measure.map_prod_map_of_aemeasurable _ _ hid hi.aemeasurable_snd,
    hp.map_eq,hi.map_eq,Measure.map_id]

def profileFlow (X : Diagram Ω) (t : ℝ) (y : ℤ) (z : Profile ℝ × Counts) : ℝ :=
  run (3/4) z.2 full 0 z.1 (X.physical t) y

lemma profileFlow_measurable (X : Diagram Ω) (t : ℝ) (y : ℤ) :
    Measurable (X.profileFlow t y) := by
  obtain ⟨R,hR,he⟩ := causal (3/4) 0 (X.physical t) y
  change Measurable (fun z => X.profileFlow t y z)
  simp_rw [profileFlow,run,he]
  exact hR.comp (((measurable_stopped _).comp
    (measurable_snd.prodMk measurable_const)).prodMk measurable_fst)

lemma evolve_joint (X : Diagram Ω) (t : ℝ) (y : ℤ) :
    Measurable (fun z : Profile ℝ × Ω => X.evolve t z.1 z.2 y) :=
  (X.profileFlow_measurable t y).comp (measurable_fst.prodMk (X.clocks.1.comp measurable_snd))

def gradient (X : Diagram Ω) (a t u : ℝ) (i : ℤ) (ω : Ω) :=
  X.score a t u (i+1) ω - X.score a t u i ω

def profileBond (X : Diagram Ω) (t : ℝ) (z : Profile ℝ × Counts) : ℝ :=
  X.profileFlow t 1 z - X.profileFlow t 0 z -
    (X.profileFlow t 1 (0,z.2) - X.profileFlow t 0 (0,z.2))

lemma profileBond_measurable (X : Diagram Ω) (t : ℝ) : Measurable (X.profileBond t) := by
  have hm := (X.profileFlow_measurable t 1).sub (X.profileFlow_measurable t 0)
  exact hm.sub (hm.comp (measurable_const.prodMk measurable_snd))

lemma profile_evolve_zero (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (t : ℝ) (i : ℤ) :
    X.evolve t 0 ω i = X.score 0 t 0 i ω := by
  obtain ⟨hb,x,q,hq,he⟩ := evolve_output h hn hd t 0 i
  obtain ⟨y,hy⟩ := score_winner hn hd 0 t 0 i
  simp only [Pi.zero_apply,zero_add] at he hb
  exact le_antisymm (he.trans_le (hq.le_score hn hd)) (hb _ _ hy)

lemma profileFlow_shift (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (t : ℝ) (i y : ℤ) (P : Profile ℝ) :
    X.profileFlow t y (repin (shift i P),shift i (X.N ω)) =
      X.evolve t P ω (y+i) - P i := by
  let Q : Profile ℝ := fun j => P j - P i
  have hs : repin (shift i P) = shift i Q := by
    funext j
    simp only [repin,shift,zero_add,Q]
  have hf : X.profileFlow t y (repin (shift i P),shift i (X.N ω)) = X.evolve t Q ω (y+i) := by
    dsimp only [profileFlow,evolve,run]
    rw [hs,show marks full = shiftMarks i (marks full) from rfl,
      translate_flow (reads_step (3/4)) hn]
    rfl
  rw [hf]
  obtain ⟨hP,x,q,hq,he⟩ := evolve_output h hn hd t P (y+i)
  obtain ⟨hQ,z,b,hb,hf'⟩ := evolve_output h hn hd t Q (y+i)
  have hp := hP z b hb
  have hq' := hQ x q hq
  unfold Q at *
  linarith only [he,hf',hp,hq']

lemma profileBond_shift (h : LineInput.{v}) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (t : ℝ) (i : ℤ) (P : Profile ℝ) :
    X.profileBond t (repin (shift i P),shift i (X.N ω)) =
      X.evolve t P ω (i+1) - X.evolve t P ω i - X.gradient 0 t 0 i ω := by
  have hz (y : ℤ) : X.profileFlow t y
      (0,shift i (X.N ω)) = X.score 0 t 0 (y+i) ω := by
    have he : repin (shift i (0 : Profile ℝ)) = 0 := by
      funext j
      simp [repin,shift]
    simpa only [he,Pi.zero_apply,sub_zero,profile_evolve_zero h hn hd] using
      profileFlow_shift h hn hd t i y 0
  dsimp only [profileBond]
  rw [profileFlow_shift h hn hd,profileFlow_shift h hn hd,hz,hz,zero_add,add_comm (1:ℤ) i]
  unfold gradient
  ring

lemma stationary_gradient_law (h : LineInput.{v}) (hv : X.Invariant ν) (t : ℝ) (i : ℤ) :
    IdentDistrib (fun z : Profile ℝ × Ω =>
      X.evolve t z.1 z.2 (i+1) - X.evolve t z.1 z.2 i - X.gradient 0 t 0 i z.2)
      (fun z : Profile ℝ × Ω =>
        X.evolve t z.1 z.2 1 - X.evolve t z.1 z.2 0 - X.gradient 0 t 0 0 z.2)
      (ν.prod X.law) (ν.prod X.law) := by
  have hg : ∀ᵐ z ∂ν.prod X.law, good (X.N z.2) ∧ exactDepth (X.N z.2) :=
    Measure.quasiMeasurePreserving_snd.ae (Anchor.anchorReader.2 Ω X.law X.N X.clocks)
  have he (j : ℤ) : IdentDistrib (fun z : Profile ℝ × Ω =>
      X.evolve t z.1 z.2 (j+1) - X.evolve t z.1 z.2 j - X.gradient 0 t 0 j z.2)
      (X.profileBond t ∘ Prod.map id X.N)
      (ν.prod X.law) (ν.prod X.law) := by
    have hl := (stationary_inputs hv j).comp (X.profileBond_measurable t)
    refine IdentDistrib.trans (IdentDistrib.symm (IdentDistrib.of_ae_eq hl.aemeasurable_fst ?_)) hl
    filter_upwards [hg] with z hz
    exact profileBond_shift h hz.1 hz.2 t j z.1
  simpa only [zero_add] using (he i).trans (he 0).symm

def profileDelta (X : Diagram Ω) (t : ℝ) (i : ℤ) (z : Profile ℝ × Ω) : ℝ :=
  repin (X.evolve t z.1 z.2) i - X.score 0 t 0 i z.2

lemma profileDelta_integrable (h : LineInput.{v}) (hl : Pinned ν) (hv : X.Invariant ν)
    (ht : 0 ≤ t) (i : ℤ) :
    Integrable (X.profileDelta t i) (ν.prod X.law) := by
  let _ := hl.1
  exact ((hv.2 t ht).1.integrable_comp (hv.1 i).1).sub
    ((X.score_integrable h 0 t 0 i).comp_snd ν)

lemma profileDelta_step (X : Diagram Ω) (t : ℝ) (i : ℤ) (z : Profile ℝ × Ω) :
    X.profileDelta t (i+1) z - X.profileDelta t i z =
      X.evolve t z.1 z.2 (i+1) - X.evolve t z.1 z.2 i - X.gradient 0 t 0 i z.2 := by
  unfold profileDelta repin
  unfold gradient
  ring

lemma stationary_error_integrable (h : LineInput.{v}) (hl : Pinned ν)
    (hv : X.Invariant ν) (ht : 0 ≤ t) :
    Integrable (fun z : Profile ℝ × Ω =>
      |X.evolve t z.1 z.2 1 - X.evolve t z.1 z.2 0 - X.gradient 0 t 0 0 z.2|) (ν.prod X.law) := by
  have hi := profileDelta_integrable h hl hv ht
  have hh : Integrable (fun z => |X.profileDelta t (0+1) z - X.profileDelta t 0 z|)
      (ν.prod X.law) := ((hi _).sub (hi _)).abs
  simp_rw [profileDelta_step] at hh
  simpa only [zero_add] using hh

lemma GapSetup.gradient_bound (G : X.GapSetup ν cap) (ht : 1 ≤ t) :
    (∫ z : Profile ℝ × Ω, |X.evolve t z.1 z.2 1 - X.evolve t z.1 z.2 0 -
      X.gradient 0 t 0 0 z.2| ∂ν.prod X.law) ≤ G.D*X.tilt t := by
  let := G.limit.1
  refine Eq.trans_le (integral_congr_ae ?_) ((G.stat.2.2 t ht).2.2)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae G.kernel.regular] with z hz
  have he (i : ℤ) : xi (3/4) (X.N z.2) (X.physical t) 0 i = X.score 0 t 0 i z.2 := by
    rw [score_zero]
    have hh := incoming (ρ := 3/4) hz.1 full i (initialWindow (X.physical t)) 0
    rw [zero_mul,sub_zero] at hh
    exact hh
  simp only [Upright.Equilibrium.bond,grad,gradient,he,zero_add]

namespace GapSetup

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ} (G : X.GapSetup ν cap)

include G in
lemma current_law (t : ℝ) (i : ℤ) :
    IdentDistrib (X.current t i) (X.current t 0) (ν.prod X.law) (ν.prod X.law) := by
  have hg : ∀ᵐ z ∂ν.prod X.law, good (X.N z.2) ∧ exactDepth (X.N z.2) :=
    Measure.quasiMeasurePreserving_snd.ae (Anchor.anchorReader.2 Ω X.law X.N X.clocks)
  let f := fun z => X.profileFlow t 0 z - t*X.speed 0
  have hm : Measurable f := (X.profileFlow_measurable t 0).sub measurable_const
  have he (j : ℤ) : IdentDistrib (X.current t j)
      (f ∘ Prod.map id X.N)
      (ν.prod X.law) (ν.prod X.law) := by
    have hl := (stationary_inputs G.inv j).comp hm
    refine IdentDistrib.trans (IdentDistrib.symm (IdentDistrib.of_ae_eq hl.aemeasurable_fst ?_)) hl
    filter_upwards [hg] with z hz
    have hs := profileFlow_shift G.line hz.1 hz.2 t j 0 z.1
    rw [zero_add] at hs
    exact congrArg (fun r => r - t*X.speed 0) hs
  exact (he i).trans (he 0).symm

end GapSetup

variable {ζ K T : ℝ}

lemma flat_ratio_upper (hf : X.FlatRatios ζ K) (hz : 0 < ζ)
    (hK : 0 < K) (hB : 0 < X.height t) (ht : 1 ≤ t) (htT : t ≤ T) :
    X.height T ≤ K*(T/t)*X.height t := by
  have hh := (hf t ht T htT).2.1
  apply (div_le_iff₀ hB).mp
  have hp := (one_le_div (zero_lt_one.trans_le ht)).mpr htT
  have hpow : (T/t)^(1-ζ) ≤ T/t :=
    (Real.rpow_le_rpow_of_exponent_le hp (sub_le_self _ hz.le)).trans_eq (Real.rpow_one _)
  exact hh.trans (mul_le_mul_of_nonneg_left hpow hK.le)

namespace GapSetup

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap T t A : ℝ} (G : X.GapSetup ν cap)

lemma current_bound (hT : 1 ≤ T) (hA : 1 ≤ A) (ht : t ∈ Icc 0 (A*T)) (i : ℤ) :
    (∫ z, |X.current t i z| ∂ν.prod X.law) ≤
      G.D*(1+G.L*A)*X.height T := by
  refine ((G.current_law t i).comp continuous_abs.measurable).integral_eq.trans_le ?_
  rw [mul_assoc]
  have hp := zero_lt_one.trans_le hA
  have hL := G.hL
  have hB := G.B_pos hT
  have hh : X.height T ≤ (1+G.L*A)*X.height T :=
    le_mul_of_one_le_left hB.le (le_add_of_nonneg_right (by positivity))
  rcases lt_or_ge t 1 with h | h
  · exact ((G.stat.2).1 t ⟨ht.1,h⟩).trans
      (le_mul_of_one_le_right G.hD.le ((G.B_one hT).trans hh))
  refine (((G.stat.2).2 t h).2.1).trans (mul_le_mul_of_nonneg_left ?_ G.hD.le)
  rcases le_total t T with h' | h'
  · refine le_trans ?_ hh
    exact (one_le_div (G.B_pos h)).mp
      ((Real.one_le_rpow ((one_le_div (zero_lt_one.trans_le h)).mpr h')
        (by norm_num : (0:ℝ) ≤ 1/8)).trans (G.ratios t h T h').1)
  refine (flat_ratio_upper G.ratios G.hζ G.hL hB hT h').trans
    (mul_le_mul_of_nonneg_right ?_ hB.le)
  exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (zero_lt_one.trans_le hT)).mpr ht.2)
    G.hL.le).trans (le_add_of_nonneg_left zero_le_one)

lemma current_prob (hT : 1 ≤ T) (hA : 1 ≤ A) (ht : t ∈ Icc 0 (A*T)) (i : ℤ)
    {u : ℝ} (hu : 0 < u) :
    (ν.prod X.law).real
      {z | (G.D*(1+G.L*A)/u)*X.height T ≤ |X.current t i z|} ≤ u := by
  have hi : Integrable (fun z => |X.current t i z|) (ν.prod X.law) :=
    (((G.inv.2 t ht.1).2 i).1).abs
  have hp := zero_lt_one.trans_le hA
  have hL := G.hL
  have hD := G.hD
  have hB := G.B_pos hT
  let M := G.D*(1+G.L*A)/u
  have hm : 0 < M := by unfold M; positivity
  refine le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hi _).trans
    ((G.current_bound hT hA ht i).trans_eq ?_)) (mul_pos hm hB)
  rw [mul_right_comm M,show M*u = G.D*(1+G.L*A) from div_mul_cancel₀ _ hu.ne']

end GapSetup

end Diagram

end TetrominoDeposition.Sh.UprightSecants.Decay.NoRowProof
