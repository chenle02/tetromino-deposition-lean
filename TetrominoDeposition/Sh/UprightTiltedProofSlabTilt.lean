/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. Restrict the uniform
tilt bound, keeping arbitrary terminal sites.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofWindowEvent
public import TetrominoDeposition.Sh.UprightTiltedProofUniform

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

theorem slab_tilt {S : Scales} {g : ℝ → ℝ} (ht : FullTilt.{u} S g) :
    UniformTilt.{u} S g := by
  intro D P₀ ξ hD hP hξ
  obtain ⟨C,c,K₀,r₀,hC,hc,hK₀,hr₀,h⟩ := ht D P₀ ξ hD hP hξ
  refine ⟨C,c,K₀,r₀,hC,hc,hK₀,hr₀,?_⟩
  intro e K r z p hK hr hp
  let a := -((e:ℝ)+K*r)
  let H := K*r*kappa g (p/S.B r)+ξ*K*S.B r
  let J : Window := ⟨fun i _ => (i:ℝ) ∈ Icc z (z+D*K*S.W r),
    fun i j => p*((j:ℝ)-i)/S.B r-H,False,fun _ _ => 0⟩
  obtain ⟨Ω,_,P,_,N,_,hm⟩ := Cell.bits_exist.{u} 1
  have hn : Clocks P N := hm.1
  have hf : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  refine J.slab (g 0) (K*r) hn e ?_ ?_
  · refine le_trans (measureReal_mono ?_) (h Ω P N _ hf K r a z p hK hr hp)
    intro w hbad hfit
    refine hbad fun b hb h₁ d hd h₂ i j hij => ⟨?_,fun h => False.elim h⟩
    rintro q ⟨hq,hs,hf'⟩
    have hz : |(q.start:ℝ)-z| ≤ D*K*S.B r^2 := by
      change (i:ℝ) ∈ Icc z (z+D*K*S.B r^2) at hij
      rw [hs,abs_of_nonneg (sub_nonneg.mpr hij.1)]
      linarith only [hij.2]
    have h₃ := hfit b d q hb hd h₁ h₂ hq hz
    rw [History.displacement,Int.cast_sub,hs,hf'] at h₃
    change p*((j:ℝ)-i)/S.B r-H ≤ _
    exact sub_le_comm.mp h₃
  · intro n _ hfit b d hbd q hq hz
    have h₂ : time d = a+K*r := by rw [hbd.2.2]; dsimp [a]; ring
    have h₃ := (hfit b hbd.1.1 hbd.2.1 d hbd.1.2.1 h₂ q.start q.finish hz).1 q
      ⟨hq,rfl,rfl⟩
    exact sub_le_comm.mp h₃

end TetrominoDeposition.Sh.Upright.TiltedPanel
