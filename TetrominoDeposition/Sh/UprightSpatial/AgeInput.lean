/- Le Chen. I5, Chapter 20. Adapted from SQ1 Q6, Sh/Tests/AgeInput.lean. -/
module

public import TetrominoDeposition.Sh.UprightSpatial.AgeOrder
public import TetrominoDeposition.Sh.UprightSpatial.LocalGroup

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.BarTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell (initialLine marks)
open Cell.Competition Cell.SpatialTest

variable {n : Counts} {i : ℤ} {t S T l : Time} {k : ℕ} {V : ℝ → ℝ}
  {w β z ε : ℝ}

lemma age_input (hn : good n) (hST : S ≤ T) (hε : 0 ≤ ε)
    (hdep : ∀ j ∈ ({i,i+1} : Finset ℤ), ¬ chain n (t-S) k j (Ioc (t-S) t))
    {a μ : ℝ} (hprev : ∀ y ∈ near i k, |straight n (t-T) (t-S) a y - μ| ≤ ε)
    (hl : l = S ∨ l = T) :
    ∃ (f : Profile ℝ) (d : ℝ), (∀ y : ℤ, |f y - a*y - d| ≤ ε) ∧
      ∀ j ∈ ({i,i+1} : Finset ℤ), Sh.run (3/4) n full (t-l) (initialLine a) t j =
        Sh.run (3/4) n full (t-S) f t j := by
  have htl : t-l ≤ t-S := tsub_le_tsub_left (hl.elim (fun e => e.ge) (fun e => hST.trans_eq e.symm)) t
  let f₀ := Sh.run (3/4) n full (t-l) (initialLine a) (t-S)
  obtain ⟨d,hd⟩ : ∃ d : ℝ, ∀ y ∈ near i k, |f₀ y - a*y - d| ≤ ε := by
    rcases hl with e|e
    · refine ⟨0,fun y _ => ?_⟩
      have he : f₀ = initialLine a := by
        unfold f₀
        rw [e]
        exact flow_init (reads_step (3/4)) hn.1 _ _ le_rfl
      simpa only [he,initialLine,sub_self,abs_zero] using hε
    · exact ⟨μ, fun y hy => by unfold f₀; rw [e]; exact hprev y hy⟩
  refine ⟨fun y => if y ∈ near i k then f₀ y else a*y+d,d,?_,?_⟩
  · intro y
    dsimp only
    by_cases hy : y ∈ near i k
    · rw [ite_eq_left hy]; exact hd y hy
    rw [ite_eq_right hy,add_sub_cancel_left,sub_self,abs_zero]
    exact hε
  · intro j hj
    have hc : Sh.run (3/4) n full (t-l) (initialLine a) t j = Sh.run (3/4) n full (t-S) f₀ t j :=
      congrFun (flow_comp (reads_step (3/4)) hn (marks full) (initialLine a) htl tsub_le_self) j
    rw [hc]
    refine local_flow (reads_step (3/4)) hn (marks full) (t-S) t tsub_le_self j k (hdep j hj)
      _ _ _ _ hn ?_ (fun _ _ _ _ _ => Iff.rfl) t ⟨tsub_le_self,le_rfl⟩
    intro y hy
    have : y ∈ near i k := near_one hj (Finset.mem_Icc.2 (by rw [abs_le] at hy; omega))
    exact (ite_eq_left this).symm

lemma age_order (hn : good n) (hST : S ≤ T) {Δ : ℝ} (hw : w < β) (hz : β < z)
    (hband : z-w ≤ 1) (hΔ : 1 ≤ (S:ℝ)*Δ)
    (hgap : Δ ≤ min (β-w) (z-β) * (secant V β z - secant V w β))
    (he : ε ≤ (S:ℝ)*Δ/16)
    (recent : ∀ j ∈ ({i,i+1} : Finset ℤ), ∀ a ∈ ({w,β,z} : Finset ℝ),
      ¬ chain n (t-S) k j (Ioc (t-S) t) ∧ |straight n (t-S) t a j - S*V a| ≤ ε)
    (early : ∀ y ∈ near i k, ∀ a ∈ ({w,z} : Finset ℝ),
      |straight n (t-T) (t-S) a y - (((t-S)-(t-T) : Time) : ℝ)*V a| ≤ ε)
    {l₁ l₂ : Time} (hl₁ : l₁ = S ∨ l₁ = T) (hl₂ : l₂ = S ∨ l₂ = T) :
    bond n t l₁ w i ≤ bond n t l₂ z i := by
  have hε : 0 ≤ (S:ℝ)*Δ/16 := by positivity
  have dep := fun j hj => (recent j hj w (by simp)).1
  obtain ⟨f,μ,hf,ef⟩ := age_input hn hST hε dep
    (fun y hy => (early y hy w (by simp)).trans he) hl₁
  obtain ⟨g,ν,hg,eg⟩ := age_input hn hST hε dep
    (fun y hy => (early y hy z (by simp)).trans he) hl₂
  have hi : i ∈ ({i,i+1} : Finset ℤ) := by simp
  have hi' : i+1 ∈ ({i,i+1} : Finset ℤ) := by simp
  have sc := fun a ha j hj => (recent j hj a ha).2.trans he
  have p₁ : 0 < β-w := sub_pos.2 hw
  have p₂ : 0 < z-β := sub_pos.2 hz
  have gap : (S:ℝ)*((V β-V w)/(β-w)) + 4*((S:ℝ)*Δ/16)/(β-w) + 1 ≤
      S*((V z-V β)/(z-β)) - 4*((S:ℝ)*Δ/16)/(z-β) := by
    let m := min (β-w) (z-β)
    have hm : 0 < m := lt_min p₁ p₂
    have m₁ : m ≤ β-w := min_le_left _ _
    have m₂ : m ≤ z-β := min_le_right _ _
    have hS : (0:ℝ) ≤ S := S.coe_nonneg
    have hSΔ : 0 ≤ (S:ℝ)*Δ := zero_le_one.trans hΔ
    have a₁ : 4*((S:ℝ)*Δ/16)/(β-w) ≤ (S:ℝ)*Δ/4/m := by
      rw [show 4*((S:ℝ)*Δ/16) = (S:ℝ)*Δ/4 by ring]; gcongr
    have a₂ : 4*((S:ℝ)*Δ/16)/(z-β) ≤ (S:ℝ)*Δ/4/m := by
      rw [show 4*((S:ℝ)*Δ/16) = (S:ℝ)*Δ/4 by ring]; gcongr
    have a₃ : (S:ℝ)*Δ/m ≤ S*(secant V β z - secant V w β) := by
      rw [div_le_iff₀ hm]
      calc (S:ℝ)*Δ ≤ S*(m*(secant V β z - secant V w β)) := by gcongr
        _ = _ := by ring
    have a₄ : 1 ≤ (S:ℝ)*Δ/2/m := by
      rw [le_div_iff₀ hm]
      have : m ≤ 1/2 := by linarith
      linarith
    have a₅ : (S:ℝ)*Δ/m = (S:ℝ)*Δ/4/m + (S:ℝ)*Δ/4/m + (S:ℝ)*Δ/2/m := by ring
    simp only [secant] at a₃
    linarith
  have ho := ordered_runs hn (tsub_le_self : t-S ≤ t) (S:=S) (i:=i)
    (vw:=V w) (vβ:=V β) (vz:=V z) hw hz hf hg (sc w (by simp) _ hi')
    (sc β (by simp) _ hi') (sc β (by simp) _ hi) (sc z (by simp) _ hi) gap
  change Sh.run (3/4) n full (t-l₁) (initialLine w) t (i+1) -
      Sh.run (3/4) n full (t-l₁) (initialLine w) t i ≤
    Sh.run (3/4) n full (t-l₂) (initialLine z) t (i+1) -
      Sh.run (3/4) n full (t-l₂) (initialLine z) t i
  rw [ef _ hi, ef _ hi', eg _ hi, eg _ hi']
  exact ho

end TetrominoDeposition.Sh.Upright.BarTest
