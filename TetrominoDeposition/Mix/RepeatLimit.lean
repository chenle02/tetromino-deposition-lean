/-
Le Chen. L:mix-repeat. The power bound at one scale, by meshes of vanishing width, uniformly
in the fraction. As `Shells.Repeat.power_limit`, with the assumed bounds for the first short
pieces and with strict conditions in place of an allowance for the speed. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RepeatCompare
public import TetrominoDeposition.Shells.Repeat.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace TetrominoDeposition.Mix.Repeated

open Cell (AxisZ)
open Shells Shells.Repeat
open Shells.Repeat.Graph (field)
open Shells.Interior (grid gridEdge GridExact gridEdge_step gridEdge_zero gridEdge_last)

variable {Ω : Type*} [MeasurableSpace Ω] {M : Measure Ω} [IsProbabilityMeasure M]
  {f : Ω → AxisZ} {Φ : ℝ → ℝ → ℝ} {v a s L δ ε e κ K q β θ m₀ M₁ H g h ε₀ : ℝ} {k : ℕ}
  {V : Finset ℤ} {I₀ A B J : Set ℤ} {c : ℤ → ℝ}

/-- The power bound at one scale s. The set Good carries the local estimates and the
bounds m₀ and M₁ for the pieces that start at a and last at most δ and L. The speed v does not occur
in the conditions on the constants, since the mesh limit is taken first. -/
theorem power_limit (hf : Measurable f) (hs : 0 < s)
    (hreg : ∀ᵐ ω ∂M, RegularAxis (f ω) ∧ Quiet a (a+s) (f ω) ∧
      ∀ n, GridExact a (a+s) n V (f ω))
    (hlaw : ∀ n, (M.map f).map (grid a (a+s) n V) =
      Measure.pi fun i => (M.map f).map fun X => grid a (a+s) n V X i)
    {Good : Set Ω} (hgood : M.real Goodᶜ ≤ ε₀)
    (hloc : ∀ ω ∈ Good, RegularAxis (f ω) → Local (f ω) Φ v a s L δ ε e κ I₀ (V : Set ℤ) ∧
      Brief (f ω) v a δ m₀ (V : Set ℤ) ∧ Brief (f ω) v a L M₁ (V : Set ℤ))
    (hθ : 0 < θ) (hP : Charge Φ K q β θ) (hv : 0 ≤ v) (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hβ : 0 < β) (he : 0 ≤ e)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/4) (hδ : 0 < δ) (hδL : δ ≤ L) (hLs : L ≤ s)
    (hc : ∀ x x' : ℤ, c x' ≤ c x + β*|(x':ℝ)-x|) (hc0 : ∀ x, 0 ≤ c x) (hcA : ∀ x ∈ A, c x = 0)
    (hI : ∀ x, c x ≤ H+g → x ∈ I₀) (hA : ∀ x, c x ≤ H → ∃ x' ∈ A, β*|(x':ℝ)-x| ≤ c x)
    (hJV : J ⊆ (V : Set ℤ)) (hAJ : A ⊆ J)
    (hlong : H + e < 3*β*(θ*L)) (hcone : q*δ+1 ≤ κ*δ) (hcone' : q*L + H/β ≤ κ*L) (hqκ : q ≤ κ)
    (g₁ : 2*ε*(2*(H+e)) + 2*K + 4*e ≤ g) (g₂ : β + β*q*δ + m₀ + 4*e ≤ g)
    (hh : 0 ≤ h) (hg0 : 0 ≤ g) (hH : 4*k*h < H) (hg : g < h) :
    M.real {ω | ¬ Joined v a s (M₁+H) A B (f ω)} ≤
      M.real {ω | ¬ JoinedIn v a s h A B J (f ω)}^k + ε₀ := by
  have hprob : IsProbabilityMeasure (M.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  set π := M.real {ω | ¬ JoinedIn v a s h A B J (f ω)} with hπ
  let cr : ℕ → ℝ := fun n => M.real (f ⁻¹' Crowded a (a+s) n V)
  have hcr : Tendsto cr atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (crowded_small (M := M) hf (by linarith : a < a+s) (hreg.mono fun _ h => ⟨h.1, h.2.1⟩) V)
    rw [ENNReal.toReal_zero] at this
    exact this
  have main : ∀ᶠ n : ℕ in atTop, M.real {ω | ¬ Joined v a s (M₁+H) A B (f ω)} ≤
      (π + cr n)^k + cr n + ε₀ := by
    have hmesh : Tendsto (fun n : ℕ => 3*(v*(s/n))) atTop (𝓝 0) := by
      have := ((tendsto_const_div_atTop_nhds_zero_nat s).const_mul v).const_mul 3
      simpa using this
    filter_upwards [eventually_gt_atTop (0:ℕ), hmesh.eventually (gt_mem_nhds (sub_pos.2 hH)),
      hmesh.eventually (gt_mem_nhds (sub_pos.2 hg))] with n hn hm₁ hm₂
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hΔ0 : 0 ≤ s/n := by positivity
    have hvΔ : 0 ≤ v*(s/n) := mul_nonneg hv hΔ0
    obtain ⟨ν, hν, law⟩ := state_law (hlaw n)
    let G := cells V (v*(s/n))
    let c' : ↥V → ℝ := fun y => c y
    let A' : Set ↥V := {y | (y:ℤ) ∈ A}
    let B' : Set ↥V := {y | (y:ℤ) ∈ B}
    let J' : Set ↥V := {y | (y:ℤ) ∈ J}
    let E : Set (Fin n × ↥V → Fin 3) := {ξ | (∀ y ∈ A', G.Low (field 0 ξ) c' 0 0 y) ∧
      (∀ y ∈ B', ¬ G.Low (field 0 ξ) c' (4*k*h) n y) ∧
      ∀ m < n, ∀ y ∈ J', ∀ z ∈ J', (∃ u, G.ok u y z) → ∀ r ≤ 4*k*h,
        G.Low (field 0 ξ) c' r m y → G.Low (field 0 ξ) c' (r+h) (m+1) z}
    let F : Set (Fin n × ↥V → Fin 3) := {ξ | ¬ G.Box (field 0 ξ) n A' B' J' (2*h)}
    have mst : Measurable (fun ω => state a (a+s) n V (f ω)) := (state_meas _ _ _ _).comp hf
    have back : ∀ T : Set (Fin n × ↥V → Fin 3),
        (Measure.pi ν).real T = M.real {ω | state a (a+s) n V (f ω) ∈ T} := by
      intro T
      have hT : MeasurableSet T := (Set.toFinite T).measurableSet
      rw [← law, Measure.map_map (state_meas _ _ _ _) hf]
      exact map_measureReal_apply mst hT
    have hpow : (Measure.pi ν).real E ≤ (Measure.pi ν).real F ^ k := by
      have := Graph.power (G := G) (s := 0) (c := c') (J := J') (A := A') (B := B') (k := k)
        (M := n) (h := h) ν hh E (fun ξ hξ => hξ.1) (fun ξ hξ => hξ.2.1) (fun ξ hξ => hξ.2.2)
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_pow]
      exact ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top _ _)) this
    have hF : (Measure.pi ν).real F ≤ π + cr n := by
      rw [back]
      refine le_trans (real_mono ?_) (measureReal_union_le _ _)
      filter_upwards [hreg] with ω hω hbox
      by_cases hC : f ω ∈ Crowded a (a+s) n V
      · exact .inr hC
      refine .inl fun hj => hbox ?_
      have hM := matches_state hs hn hω.2.1 (hω.2.2 n)
      obtain ⟨p, h1, h2, h3, h4, h5⟩ := box_of_joined hJV hM
        (fun l hl => sparse_of hω.1 hω.2.1 hC hl) (gridEdge_zero _ _ _) (gridEdge_last _ _ hn) hj
      exact ⟨p, h1, h2, h3, h4, by positivity, fun i j hi hij hj' =>
        (h5.2 i j hi hij hj').trans (by linarith)⟩
    have hE : M.real {ω | ¬ Joined v a s (M₁+H) A B (f ω)} ≤
        (Measure.pi ν).real E + cr n + ε₀ := by
      rw [back]
      refine le_trans (real_mono (T := ({ω | state a (a+s) n V (f ω) ∈ E} ∪
        f ⁻¹' Crowded a (a+s) n V) ∪ Goodᶜ) ?_) ((measureReal_union_le _ _).trans
          (add_le_add (measureReal_union_le _ _) hgood))
      filter_upwards [hreg] with ω hω hnot
      by_cases hG : ω ∈ Good
      swap
      · exact .inr hG
      by_cases hC : f ω ∈ Crowded a (a+s) n V
      · exact .inl (.inr hC)
      obtain ⟨hl, hb₀, hb₁⟩ := hloc ω hG hω.1
      have hM := matches_state hs hn hω.2.1 (hω.2.2 n)
      have hsp := fun l (hl : l < n) => sparse_of hω.1 hω.2.1 hC hl
      refine .inl (.inl ⟨fun y hy => low_start hcA hy, fun y hy hlow => hnot ?_, ?_⟩)
      · exact low_stop hω.1 hl hb₁ hθ hP hv hβ hε' hδ hδL hLs hc0
          (fun x hx => hI x (by linarith)) hA (fun x hx => hJV (hAJ hx)) hlong hcone' hΔ0 hM
          (gridEdge_zero _ _ _) (gridEdge_last _ _ hn) (by linarith) hy hlow
      · rintro m hm y - z - ⟨u, hu⟩ r hr hlow
        have hyz : |((z:ℤ):ℝ)-(y:ℤ)| ≤ 1 := by
          rcases (hu : Ok u y z) with h1 | ⟨-, h1⟩
          · rw [h1]; simp
          · exact_mod_cast h1
        exact low_next hω.1 hl hb₀ hθ hP hv hK hq hβ he hε hε' hδ hδL hc hc0 hI hlong hcone hqκ
          g₁ g₂ hΔ0 hM hsp (gridEdge_zero _ _ _) (gridEdge_last _ _ hn) (by linarith) (by linarith)
          hm hyz hlow
    have hb : (Measure.pi ν).real F ^ k ≤ (π + cr n)^k :=
      pow_le_pow_left₀ measureReal_nonneg hF k
    linarith
  have lim : Tendsto (fun n => (π + cr n)^k + cr n + ε₀) atTop (𝓝 ((π+0)^k + 0 + ε₀)) :=
    (((tendsto_const_nhds.add hcr).pow k).add hcr).add tendsto_const_nhds
  have := ge_of_tendsto lim main
  simpa using this

end TetrominoDeposition.Mix.Repeated
