/- Le Chen. J1–J3. Count bad radii on the original strip law before translating to random cuts. -/
module

public import TetrominoDeposition.Sh.Swap.Guard
public import TetrominoDeposition.Exchange.Radii.Meet
public import TetrominoDeposition.Exchange.Radii.Lists
public import TetrominoDeposition.Ordered.CutTail
public import TetrominoDeposition.Shells.Variables.Excess

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Trial

variable {t : Trial} {R : Type} [MeasurableSpace R] {κ : Measure R}
  {c : Changes R} {C p : ℝ} {j i b : ℕ} {x y : Pairs} {G : Set Pairs}

variable {τ : Measure Cut} {ε K : ℝ}

lemma lens_preserves [IsProbabilityMeasure τ] (hM : t.M.Law) :
    MeasurePreserving t.lenses (Ordered.jointLaw τ t.M.μ) t.M.fresh := by
  have hm := hM.1
  have hs := (MeasurePreserving.id (τ.prod τ)).skew_product
    (g := Radii.lens t.M.translates t.T) (Radii.lens_meas t.M.translates hM.2.2.2.1)
    (ae_of_all _ fun o =>
      (Radii.lens_law (A := t.T) (Space.reads hM) t.M.translates hM.2.2.2.1 o).map_eq)
  exact measurePreserving_snd.comp hs

lemma many_eq (t : Trial) (E : ℕ → Set Pairs) :
    t.many E = Ordered.excess (fun i => E (Radii.level t.B.ρ t.n i)) := by
  ext x
  unfold many indices levels Ordered.excess
  simp only [mem_ofPred_eq,Radii.indices_card,Radii.failures_card]

def shellLoss (B : Setting) (n : ℕ) :=
  Variables.excess B.U B.σ B.Z B.D (1-B.ρ/2) (1-B.ρ/4) n (1/100)

lemma many_shells [IsProbabilityMeasure τ] (hM : t.M.Law)
    (hg : t.B.Geometry) (hU : t.B.ShellInput t.M) :
    MeasurableSet (t.many (fun j => (t.shells j)ᶜ)) ∧
    (Ordered.jointLaw τ t.M.μ).real (t.many (fun j => (t.shells j)ᶜ)) =
      (t.M.fresh.map values).real (shellLoss t.B t.n) := by
  have hm := hM.1
  have hv : MeasurePreserving t.viewAt (Ordered.jointLaw τ t.M.μ) (t.M.fresh.map values) :=
    (show MeasurePreserving values t.M.fresh _ from ⟨Radii.values_meas',rfl⟩).comp
      (lens_preserves hM)
  have h : MeasurableSet (shellLoss t.B t.n) := Variables.excess_meas hU.1 hg.1
  have e : t.many (fun j => (t.shells j)ᶜ) = t.viewAt ⁻¹' shellLoss t.B t.n := by
    rw [many_eq]
    exact Radii.excess_view
  rw [e]
  exact ⟨h.preimage hv.measurable,congrArg ENNReal.toReal (hv.measure_preimage h.nullMeasurableSet)⟩

lemma rare_many [IsProbabilityMeasure τ] (hM : t.M.Law) (hε : ε ∈ Ioo 0 1)
    {F : ℕ → Set (Clock × Clock)} (h : ∀ j ∈ t.indices, Setting.Extra t.M j (ε^200) (F j)) :
    let E := t.many (fun j => (t.lenses ⁻¹' F j)ᶜ)
    MeasurableSet E ∧ (Ordered.jointLaw τ t.M.μ).real E ≤
      2 * (2*ε) ^ Ordered.dyadicCount t.n t.B.ρ := by
  have hm := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Space.fresh; infer_instance
  let l := Radii.level t.B.ρ t.n
  let A := fun i => (F (l i))ᶜ
  have hl (i) := h (l i) (Radii.level_mem i)
  have ha (i) : MeasurableSet (A i) := (hl i).1.compl
  have he : Ordered.LocalTest t.M.fresh ε A := by
    refine ⟨fun i => (hl i).2.1,Radii.paritySupply 1 t.M.μ counts (fun _ => full)
      (Space.reads hM) _ l A (Radii.level_anti _ _) ha ?_⟩
    exact fun i X Y hs => not_congr ((hl i).2.2 X Y hs)
  have hA := Ordered.excess_meas ha
  have ev : t.many (fun j => (t.lenses ⁻¹' F j)ᶜ) = t.lenses ⁻¹' Ordered.excess A := by
    rw [many_eq]
    ext x
    simp only [mem_preimage,Ordered.excess,mem_ofPred_eq,Ordered.failures,mem_compl_iff,A,l]
  dsimp only
  rw [ev]
  have hv := lens_preserves (τ := τ) hM
  refine ⟨hA.preimage hv.measurable,?_⟩
  rw [measureReal_def,hv.measure_preimage hA.nullMeasurableSet]
  exact he.tail hε.1.le hε.2.le

lemma losses_bound [IsProbabilityMeasure τ] [IsProbabilityMeasure κ]
    (hM : t.M.Law) (hg : t.B.Geometry) (hU : t.B.ShellInput t.M)
    (hc : ChangesAt t.B t.M t.n κ c C) (hd : ∀ i ∈ t.indices, t.covers i)
    (hp : 0 < p) (hC : 0 < C) (hε : ε ∈ Ioo 0 1)
    {extra : ℕ → Set (Clock × Clock)}
    (he : ∀ j ∈ t.indices, Setting.Extra t.M j (ε^200/2) (extra j))
    (ht : ∀ j ∈ t.indices, (t.M.fresh.map values).real (t.strips b j)ᶜ ≤
      ε^200/2 / (1 + C/(p/2)))
    (hs : (t.M.fresh.map values).real (shellLoss t.B t.n) ≤ K * (t.n:ℝ)^(-20:ℝ))
    (hn : 1 ≤ (t.n : ℝ))
    (hw : (2*ε) ^ Ordered.dyadicCount t.n t.B.ρ ≤ (t.n : ℝ)^(-19 : ℝ)) (hk : 0 < K) :
    MeasurableSet (t.losses κ c extra p b) ∧
    (Ordered.jointLaw τ t.M.μ).real (t.losses κ c extra p b) ≤
      (K+2) * (t.n : ℝ)^(-19:ℝ) := by
  have hm := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Space.fresh; infer_instance
  have hF (j) (hj : j ∈ t.indices) :
      Setting.Extra t.M j (ε^200) (extra j ∩ t.trust κ c p b j) := by
    have h := both (t := t) (he j hj) (trust_extra hM hg hU hc hj (hd j hj) hp hC (ht j hj))
    rwa [add_halves] at h
  obtain ⟨h₁,g₁⟩ := many_shells (τ := τ) hM hg hU
  obtain ⟨h₂,g₂⟩ := rare_many (τ := τ) hM hε hF
  refine ⟨h₁.union h₂,(measureReal_union_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add ((g₁.trans_le hs).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) hk.le))
    (g₂.trans (mul_le_mul_of_nonneg_left hw (by norm_num)))

end Trial

end TetrominoDeposition.Sh.Swap
