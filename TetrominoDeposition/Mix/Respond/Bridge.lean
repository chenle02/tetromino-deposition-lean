/-
Le Chen. L:mix-curvature: a diagram at a sticky age s as a record `Age`.
The set of offers consists of all paths from height 0 to s ending at the site 0. All heights
are in sticky units. The fresh two-directions input is read on the product with [0,1]. Book,
Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Respond.Lower
public import TetrominoDeposition.Mix.Respond.Clip
public import TetrominoDeposition.Mix.Restrict.Closure
public import TetrominoDeposition.Ring.Join.Coins
public import TetrominoDeposition.Ages.BandCurvature

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Respond

open Graphical Cell
open Ages (Diagram)
open Endgame.Curvature (squareInc)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- A path from below, as a start with its reward in sticky units. The drift is subtracted. -/
def sticky (s : ℝ) (p : Endgame.Trail) : ℤ × ℝ := (p.2.1, X.d * p.2.2 - X.drift * s)

/-- The record of the diagram X at the age s, with the unit of height A. -/
def ageAt (s A : ℝ) : Age S where
  offers ω := sticky X s '' routes (X.N ω) (marks (X.B ω)) 0 (X.physical s) 0
  top ω P := X.evolve s P ω 0
  near r ω P := X.d * Endgame.readValue .start (X.physical s) 0 r (X.N ω) (X.B ω)
    (fun i => P i / X.d) - X.drift * s
  mean := s * X.speed 0
  b := A

variable {X} {s A : ℝ} {ω : S}

lemma offer_scaled (P : Profile ℝ) (p : Endgame.Trail) :
    offer P (sticky X s p) =
      X.d * Endgame.offer (fun i => P i / X.d) p - X.drift * s := by
  rw [Restrict.offer_sticky, offer, sticky]
  ring

lemma scaled_greatest {P : Profile ℝ} {R : Set Endgame.Trail} {m : ℝ}
    (h : IsGreatest (Endgame.offer (fun i => P i / X.d) '' R) m) :
    IsGreatest (offer P '' (sticky X s '' R)) (X.d * m - X.drift * s) := by
  constructor
  · obtain ⟨p,hp,he⟩ := h.1
    exact ⟨_,mem_image_of_mem _ hp,by rw [offer_scaled, he]⟩
  · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    rw [offer_scaled]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (h.2 (mem_image_of_mem _ hp))
      X.d_pos.le) _

lemma within_iff (p : Endgame.Trail) (r : ℕ) :
    Endgame.Within .start 0 r p ↔ |p.2.1| ≤ (r:ℤ) := by
  change |(p.2.1 : ℝ) - ((0:ℤ):ℝ)| ≤ (r:ℝ) ↔ _
  rw [Int.cast_zero, sub_zero]
  exact_mod_cast Iff.rfl

lemma near_set (r : ℕ) : {p ∈ (ageAt X s A).offers ω | |p.1| ≤ (r:ℤ)} =
    sticky X s '' {p ∈ routes (X.N ω) (marks (X.B ω)) 0 (X.physical s) 0 |
      Endgame.Within .start 0 r p} := by
  ext q
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,hr⟩
    exact ⟨p,⟨hp,(within_iff p r).2 hr⟩,rfl⟩
  · rintro ⟨p,⟨hp,hr⟩,rfl⟩
    exact ⟨⟨p,hp,rfl⟩,(within_iff p r).1 hr⟩

lemma good_at (hn : good (X.N ω)) : (ageAt X s A).Good ω := by
  constructor
  · intro P
    exact scaled_greatest (Endgame.full_max hn (X.B ω) (X.physical s) 0 fun i => P i / X.d)
  · intro r P
    rw [near_set]
    change IsGreatest _ (X.d * Endgame.readValue _ _ _ _ _ _ _ - _)
    rw [Endgame.read_eq hn (Nat.cast_nonneg r)]
    exact scaled_greatest (Endgame.limited_max hn (Nat.cast_nonneg r) .start (X.physical s) 0
      fun i => P i / X.d)

lemma cover_at : ∃ N : S → ℕ, Covers X.law (ageAt X s A) N := by
  let k := fun w => cellSearch (X.N w) 0 (X.physical s) 0
  have h := cell_depth X.clocks.1 (show (0 : Time) ≤ X.physical s from bot_le) 0
  have hm : AEMeasurable k X.law := h.2.1
  refine ⟨fun w => hm.mk k w + 1, hm.measurable_mk.add measurable_const, ?_, ?_⟩
  · intro z
    have hi : Integrable (fun w => Real.exp (z * k w)) X.law := (h.2.2.2.2 z).1
    refine (hi.mul_const (Real.exp z)).congr ?_
    filter_upwards [hm.ae_eq_mk] with w hw
    change Real.exp (z * k w) * Real.exp z = Real.exp (z * ((hm.mk k w + 1 : ℕ) : ℝ))
    rw [← Real.exp_add, hw, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  · filter_upwards [search_event X.clocks.1, hm.ae_eq_mk] with w hw he
    refine ⟨good_at hw.1, Nat.succ_pos _, ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    have hs : p.1.length ≤ k w := short_route hw.2 bot_le hp
    have hx : |p.2.1 - (0:ℤ)| ≤ (p.1.length : ℤ) := (cell_size hp).1
    rw [sub_zero] at hx
    change |p.2.1| ≤ _
    omega

theorem fit_at (X : Diagram S) (s A : ℝ) : (ageAt X s A).Fit X.law where
  top_meas := (X.evolve_joint s 0).comp measurable_swap
  near_meas r := ((Endgame.read_meas (X.clocks.1.1.comp measurable_fst)
    (X.clocks.2.1.comp measurable_fst)
    (Measurable.of_eval fun _ => measurable_snd.eval.div_const _) .start (X.physical s) 0
    r).const_mul X.d).sub measurable_const
  reach := cover_at

lemma gain_at (z : Profile ℝ × S) : (ageAt X s A).gain z.swap = X.current s 0 z := by
  change X.evolve s z.1 z.2 0 - s * X.speed 0 - z.1 0 = X.evolve s z.1 z.2 0 - z.1 0 - _
  ring

section Law

variable {ξ : Gaussian.Law} [IsProbabilityMeasure ξ]

lemma swap_pres : MeasurePreserving Prod.swap (X.law.prod ξ) (ξ.prod X.law) :=
  Measure.measurePreserving_swap

lemma moment_at {q C u : ℝ} (h : Endgame.Moment (ξ.prod X.law) (X.current s 0) q C u) :
    Endgame.Moment (X.law.prod ξ) (ageAt X s A).gain q C u := by
  have e : (ageAt X s A).gain = X.current s 0 ∘ Prod.swap := funext fun w => gain_at w.swap
  have hs := swap_pres (X := X) (ξ := ξ)
  refine ⟨((fit_at X s A).gain_meas).aemeasurable, ?_, ?_⟩
  · rw [e]
    exact hs.integrable_comp_of_integrable h.2.1
  · rw [e]
    exact (hs.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
      fun z => |X.current s 0 z| ^ q).trans_le h.2.2

lemma far_at (r : ℕ) : (X.law.prod ξ).real ((ageAt X s A).far r) =
    (ξ.prod X.law).real (strays X .start s 0 r) := by
  have e : (ageAt X s A).far r = MeasurableEquiv.prodComm ⁻¹' strays X .start s 0 r := by
    ext ⟨ω,P⟩
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,he,hr⟩
      refine ⟨p,hp,?_,fun h => hr ((within_iff p r).1 h)⟩
      rw [offer_scaled] at he
      exact mul_left_cancel₀ X.d_pos.ne' (sub_left_injective he)
    · rintro ⟨p,hp,he,hr⟩
      refine ⟨_,mem_image_of_mem _ hp,?_,fun h => hr ((within_iff p r).2 h)⟩
      change offer P (sticky X s p) = _
      rw [offer_scaled]
      exact congrArg (fun u => X.d * u - X.drift * s) he
  rw [e, measureReal_def, measureReal_def]
  congr 1
  have h : MeasurePreserving (MeasurableEquiv.prodComm (α := S) (β := Profile ℝ))
    (X.law.prod ξ) (ξ.prod X.law) := Measure.measurePreserving_swap
  exact h.measure_preimage_equiv _

lemma cov_at (r : ℕ) : (ageAt X s A).gainCov X.law ξ r = squareCov X ξ s r := by
  unfold Age.gainCov squareCov
  have e : (ageAt X s A).gain = X.current s 0 ∘ Prod.swap := funext fun w => gain_at w.swap
  have h : (X.law.prod ξ).map (MeasurableEquiv.prodComm (α := S) (β := Profile ℝ)) =
    ξ.prod X.law := (swap_pres (X := X) (ξ := ξ)).map_eq
  rw [← h, covariance_map_equiv, e]
  rfl

lemma lean_at {d : ℝ≥0} (hw : Gaussian.Walk ξ d) :
    (ageAt X s A).slopeMean X.law ξ = leanMean X ξ s := by
  funext h
  unfold leanMean Age.slopeMean
  rw [← (swap_pres (X := X) (ξ := ξ)).integral_comp
    MeasurableEquiv.prodComm.measurableEmbedding]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hw.1] with w hx
  change X.evolve s _ w.1 0 - s * X.speed 0 =
    X.evolve s _ w.1 0 - (w.2 0 + h * ((0:ℤ):ℝ)) - s * X.speed 0
  rw [hx]
  simp

lemma response_at {d : ℝ≥0} (hw : Gaussian.Walk ξ d) :
    (ageAt X s A).response X.law ξ = responseAt X ξ s := by
  unfold Age.response responseAt
  rw [lean_at hw]

lemma tilt_at {d : ℝ≥0} (hw : Gaussian.Walk ξ d) {h : ℝ}
    (hi : Integrable ((ageAt X s A).tilt h) (X.law.prod ξ)) :
    Integrable (fun z => X.current s 0 (fun i => z.1 i + h * (i:ℝ), z.2)) (ξ.prod X.law) := by
  refine ((Measure.measurePreserving_swap (μ := ξ) (ν := X.law)).integrable_comp_of_integrable
    hi).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw.1] with z hx
  change X.evolve s _ z.2 0 - s * X.speed 0 =
    X.evolve s _ z.2 0 - (z.1 0 + h * ((0:ℤ):ℝ)) - s * X.speed 0
  rw [hx]
  simp

end Law

/-- E:mix-11 at one age, on the product of the clocks with one uniform coordinate. -/
theorem directions_at (h : UniformDirections.{v}) :
    ∃ v₁ c C s₀ : ℝ, 0 < v₁ ∧ 0 < c ∧ 0 < C ∧ 1 ≤ s₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s A : ℝ), s₀ ≤ s → IsScale X s A →
        TwoWays X.law (ageAt X s A) v₁ c C := by
  obtain ⟨v₁,c,C,s₀,hv,hc,hC,hs,choose⟩ := h
  refine ⟨v₁,c,C,s₀,hv,hc,hC,hs,fun S _ X s A hsA hA => ?_⟩
  obtain ⟨F,-,-,use⟩ := choose X.α X.pos s A hsA
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let Y : Diagram (S × ℝ) := ⟨X.α,X.pos,X.law.prod μ,inferInstance,X.N ∘ Prod.fst,
    X.B ∘ Prod.fst,Ring.Join.pull_marked X.clocks measurePreserving_fst⟩
  have hY : Y.speed = X.speed := Ages.Diagram.speed_same Y X rfl
  have hp := use (S × ℝ) Y Prod.snd rfl (by unfold IsScale; rw [hY]; exact hA)
    (measurePreserving_snd (μ := X.law) (ν := μ)).hasLaw
    (indepFun_prod (X.clocks.1.1.prodMk X.clocks.2.1) measurable_id)
  choose Q hQ using hp
  refine ⟨fun τ w => F τ ((X.N w.1, marks (X.B w.1)), w.2),Q,fun τ => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hQ τ
  rw [hY] at h₄ h₅
  refine ⟨?_,h₂,h₃,h₄,h₅⟩
  filter_upwards [h₁, Measure.quasiMeasurePreserving_fst.ae (search_event X.clocks.1)]
    with w hw hg
  obtain ⟨k,hk,he⟩ := hw
  have ht : Y.slab 0 s = initialWindow (Y.physical s) := by
    simp [Diagram.slab,moveWindow,Diagram.physical,initialWindow]
  rw [ht] at hk
  obtain ⟨l,hl⟩ := ((passage_coe hg.1 bot_le).mp hk).1
  refine ⟨(l,_,k),hl,Prod.ext rfl ?_⟩
  rw [he, zero_mul, add_zero]
  rfl

end TetrominoDeposition.Mix.Respond
