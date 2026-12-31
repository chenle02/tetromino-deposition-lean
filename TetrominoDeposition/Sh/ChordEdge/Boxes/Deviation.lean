/-
Le Chen. P:sh-chord B1. Upper deviations on prescribed lists after clipping. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.BoxNorm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open Link.MarkReplace
open Edge (row rev maxSum listOf signedBall listConst)

variable {μ : Measure Mark} {Q : Measure Film} [IsProbabilityMeasure Q]
  {f : Film} {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time} {x y z q : ℤ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {g : Ω → Film}

variable [IsProbabilityMeasure P]

variable {γ ξ H κ : ℝ}

/-- With rate κ, choosing the list variation per step this small leaves
at least half the exponential rate for the union bound. -/
lemma entropy (hκ : 0 < κ) (hu : κ ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ * Real.log (16/κ) ≤ κ/4 := by
  have hl : 0 < Real.log (16/κ) := Real.log_pos (by rw [lt_div_iff₀ hκ]; linarith)
  exact ⟨κ / (4 * Real.log (16/κ)),by positivity,le_of_eq (by field_simp)⟩

lemma deviation (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    {Y : ℕ → ℤ → Film → ℝ} (hmeas : ∀ i j, Measurable (Y i j))
    (hY : ∀ i j f, |Y i j f| ≤ H) (hH : 0 < H) (hξ : 0 < ξ)
    (hm : ∀ k i j, ∫ ω, rowOf g t k Y i j ω ∂P ≤ -ξ)
    (he : κ = ξ^2 / (8 * H^2)) (hκ : 0 < κ) (hu : κ ≤ 1)
    (hγ : 0 < γ) (hl : γ * Real.log (16/κ) ≤ κ/4) :
    ∀ᶠ k : ℕ in atTop, AtLeast P (7/8) fun ω =>
      ∀ s ∈ signedBall k ⌊γ * k⌋₊,
        ∑ i ∈ Finset.range k, rowOf g t k Y i (listOf s i) ω < -(ξ*k)/2 := by
  filter_upwards [Edge.exp_half_eventually hκ (by norm_num : (0:ℝ) < 1/8)] with k hk
  have h := Edge.lists_hoeffding (rowOf_indep hc hg t k hmeas)
    (rowOf_meas hg.measurable t k hmeas) hH hξ.le (fun i j _ => hY i j _)
    (hm k) (signedBall k ⌊γ*k⌋₊) (fun s => listOf s) k
  rw [show -(k * ξ^2) / (8 * H^2) = -(κ*k) by rw [he]; ring] at h
  have h' := h.trans (Edge.lists_small hκ (by linarith) hγ.le hl k)
  refine AtLeast.of_outer (h'.trans (hk.le.trans (by norm_num : (1:ℝ)/8 ≤ 1 - 7/8)))
    (ae_of_all _ ?_)
  exact fun _ hn s hs => lt_of_not_ge fun hbad => hn ⟨s,hs,hbad⟩

def capped (t : Time) (m : ℕ) (v M r σ b H : ℝ) (Z : ℕ → ℤ → ℤ)
    (i : ℕ) (j : ℤ) (f : Film) :=
  Edge.clipB H (read t m (-b) (offer v M r σ b) (Z i j) f)

lemma capped_mean (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (he : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω))
    (hH : 0 < H) (hb : b ≤ H) (hi : Integrable (box μ N B v M r ρ σ b z) P)
    (hm : (∫ ω, box μ N B v M r ρ σ b z ω ∂P) ≤ -ξ)
    (Z : ℕ → ℤ → ℤ) (k i : ℕ) (j : ℤ) :
    ∫ ω, rowOf g (chordTime μ r) k
      (capped (chordTime μ r) ⌊ρ*r⌋₊ v M r σ b H Z) i j ω ∂P ≤ -ξ := by
  let t := chordTime μ r
  let m := ⌊ρ*r⌋₊
  let F := offer v M r σ b
  let A := box μ N B v M r ρ σ b z
  obtain ⟨hu,ha⟩ := box_read hc hg he v M r ρ σ b z
  have hd := ((read_law (t:=t) (m:=m) (a:=-b) (F:=F) hc hg (rev k i) (Z i j) z).trans
    (IdentDistrib.of_ae_eq (field_meas hg.measurable).aemeasurable ha)).comp (Edge.clipB_meas H)
  have hi' : Integrable (fun ω => Edge.clipB H (A ω)) P :=
    (integrable_const H).mono' ((Edge.clipB_meas H).comp_aemeasurable
      hi.aemeasurable).aestronglyMeasurable (ae_of_all _ fun _ => Edge.abs_clipB hH.le _)
  refine hd.integral_eq.trans_le ((integral_mono_ae hi' hi ?_).trans hm)
  filter_upwards [hu] with ω hω
  have ha' : -b ≤ A ω := hω.2 (.inl rfl)
  exact max_le ((neg_le_neg hb).trans ha') (min_le_left _ _)

end TetrominoDeposition.Sh.ChordEdge.Boxes
