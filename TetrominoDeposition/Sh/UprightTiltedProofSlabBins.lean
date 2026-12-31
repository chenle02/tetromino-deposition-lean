/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. L:tt-bins (Chapter 16) for
physical bar rewards.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofLeast
public import TetrominoDeposition.Sh.UprightTiltedProofSlabTilt
public import TetrominoDeposition.Sh.UprightTiltedProofUpperBins
public import TetrominoDeposition.Shells.AxisShift.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

open Slab (two)

lemma joint_failure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L H A : Ω → Prop} {x y : ℝ}
    (hl : P.real {w | ¬ L w} ≤ x) (hh : P.real {w | ¬ H w} ≤ y)
    (h : ∀ w, L w → H w → A w) :
    P.real {w | ¬ A w} ≤ x+y := by
  have hs : {w | ¬ A w} ⊆ {w | ¬ L w} ∪ {w | ¬ H w} := by
    intro w hw
    by_cases hw' : L w
    · exact Or.inr fun hu => hw (h w hw' hu)
    · exact Or.inl hw'
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add hl hh))

/-- The same event supplies lower bounds for every competitor and a witness
for every pair in the two bins. The constants do not depend on the clock space. -/
theorem slab_bins (paths : UprightPaths.{u}) {S : Scales} {g : ℝ → ℝ}
    (hS : S.Physical g) (hv : Upright.Speed.{u} g) (hF : FixedTails.{u} (g 0) S.B)
    (hd : TwoBins.{u} (g 0) S) (hM : MeanLimit.{u} S g) (ht : FullTilt.{u} S g) :
    PrescribedBins.{u} S g := by
  intro D ξ hD hξ
  have h : Dual.Standing S g := ⟨hS,hv.1,hv.2.1⟩
  obtain ⟨Ω,_,P,_,N,_,hm⟩ := Cell.bits_exist.{u} 1
  have hn : Clocks P N := hm.1
  have hf : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  have ht' : Slab.Tilt (P.prod P) (two N) S g := by
    intro D P₀ ξ hD hP hξ
    obtain ⟨C,c,M₀,r₀,hC,hc,_,_,ht⟩ := ht D P₀ ξ hD hP hξ
    exact ⟨C,c,M₀,r₀,hC,hc,ht Ω P N _ hf⟩
  have hQ : 0 ≤ D+2 := by positivity
  obtain ⟨C,c,K₁,r₁,hC,hc,hK₁,hr₁,hl⟩ :=
    Slab.lower_bins h ht' (D := 1) zero_lt_one hQ hξ
  obtain ⟨H,k,ν,K₂,r₂,hH,hk,hν,_,_,hu⟩ := upper_bins axisShift paths h hv hF hM hd hD hξ
  obtain ⟨_,r₃,_,_,hb⟩ := Costs.phi_close h hQ hξ
  refine ⟨C+H,min c k,min 1 ν,max K₁ K₂,max r₁ (max r₂ r₃),by positivity,
    lt_min hc hk,lt_min zero_lt_one hν,hK₁.trans (le_max_left _ _),
    hr₁.trans (le_max_left _ _),?_⟩
  intro e K r z w hK hr hz
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hK
  obtain ⟨hr₁',hr'⟩ := max_le_iff.mp hr
  obtain ⟨hr₂,hr₃⟩ := max_le_iff.mp hr'
  have hK' := hK₁.trans hk₁
  have hK₀ := zero_lt_one.trans_le hK'
  have hr₀ := h.t₀_pos.trans_le (hr₁.trans hr₁')
  have hW : 0 ≤ S.W r := sq_nonneg _
  let a := -((e:ℝ)+K*r)
  let value : ℤ → ℤ → ℝ := fun i j => K*r*Dual.phi g (((j:ℝ)-i)/(K*r))
  let J : Window := ⟨fun i j => |(i:ℝ)-z| ≤ S.W r ∧ |(j:ℝ)-w| ≤ S.W r,
    fun i j => value i j-ξ*K*S.B r,True,fun i j => value i j+ξ*K*S.B r⟩
  refine J.slab (g 0) (K*r) hn e ?_ ?_
  · refine le_trans ?_ (two_errors hC hH hc hk hK')
    refine joint_failure (hl K r a z hk₁ hr₁') (hu Ω P N _ hf K r a z w hk₂ hr₂ hz) ?_
    intro ω low high b h₁ h₂ d h₃ h₄ i j hij
    refine ⟨?_,fun _ => high b d i j h₁ h₃ h₂ h₄ hij.1 hij.2⟩
    rintro p ⟨hp,hi,hj⟩
    have ⟨hs,hd'⟩ := between_bins hK' hW hz hij.1 hij.2
    have hs' : |(p.start:ℝ)-z| ≤ 1*K*S.B r^2 := by rw [hi]; exact hs
    have hdp : (p.displacement:ℝ) = (j:ℝ)-i := by rw [History.displacement,Int.cast_sub,hi,hj]
    have h₅ := low b d p h₁ h₃ h₂ h₄ hp hs' (by rw [hdp]; exact hd')
    rw [hdp] at h₅
    exact h₅
  · intro n hg hfit b d hbd i j hi hj q
    have h₂ : time d = a+K*r := by rw [hbd.2.2]; dsimp [a]; ring
    have hs := (between_bins hK' hW hz hi hj).2
    have hq : |q| ≤ (D+2)*S.u r := by
      dsimp only [q,Scales.u]
      rw [abs_div,abs_of_pos (mul_pos hK₀ hr₀),div_le_iff₀ (mul_pos hK₀ hr₀)]
      refine hs.trans_eq ?_
      field_simp
    have hf' := hfit b hbd.1.1 hbd.2.1 d hbd.1.2.1 h₂ i j ⟨hi,hj⟩
    exact ⟨(hb r q hr₃ hq).1,least_in_band paths hg hbd.1 hf'.1 (hf'.2 trivial)⟩

end TetrominoDeposition.Sh.Upright.TiltedPanel
