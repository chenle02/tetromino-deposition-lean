/- Le Chen. J1–J3. Take the conull set once, before selecting the radius or the successful additions. -/
module

public import TetrominoDeposition.Sh.Swap.Renew
public import TetrominoDeposition.Exchange.Radii.Extra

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

variable {τ : Measure Cut}

structure Typical (t : Trial) (κ : Measure R) (c : Changes R) (x : Pairs) : Prop where
  exacts : ∀ j ∈ t.indices, ∀ᵐ a ∂κ, t.exactAt c j x a
  joint : ∀ j, x ∈ t.success j → x ∈ (t.patch j).joint
  fill : ∀ j, t.Filled j x

structure RegularInput (t : Trial) (κ : Measure R) (c : Changes R) (x : Pairs) : Prop where
  typical : t.Typical κ c x
  changes : ∀ j ∈ t.indices, ∀ᵐ a ∂κ, t.exactAt c j x a ∧ t.Typical κ c (t.change c j x a)

lemma typical_ae [IsProbabilityMeasure τ] [IsProbabilityMeasure κ]
    (hM : t.M.Law) (hg : t.B.Geometry)
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (law : OperationLaws t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T) t.M.μ τ)
    (hf : ∀ j, Ordered.FixedLaws (Ordered.jointLaw τ t.M.μ) t.M.fresh t.weights (t.patch j))
    (hc : ChangesAt t.B t.M t.n κ c C) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, t.Typical κ c x := by
  have hm := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Space.fresh; infer_instance
  have hx (j : t.indices) := exact_ae (j := j) hM hg op law hc j.2
  have hy (j : ℕ) := Measure.ae_ae_of_ae_prod (law.fresh (t.B.hole j))
  filter_upwards [ae_all_iff.2 hx,ae_all_iff.2 fun j => (hf j).good_joint,ae_all_iff.2 hy]
    with x h₁ h₂ h₃
  exact ⟨fun j hj => h₁ ⟨j,hj⟩,h₂,h₃⟩

lemma regular_ae [IsProbabilityMeasure τ] [IsProbabilityMeasure κ]
    (hM : t.M.Law) (hc : ChangesAt t.B t.M t.n κ c C)
    (ht : ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, t.Typical κ c x) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, t.RegularInput κ c x := by
  have hm := hM.1
  have ha (j : t.indices) : ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, ∀ᵐ a ∂κ,
      t.Typical κ c (t.change c j x a) := by
    obtain ⟨_,H⟩ := (hc j j.2).1
    have hd := change_law (j := j) hM hc j.2 (τ.prod τ)
    exact Measure.ae_ae_of_ae_prod (ae_of_ae_map (change_meas hM H.meas).aemeasurable
      ((Measure.absolutelyContinuous_of_le_smul hd).ae_le ht))
  filter_upwards [ht,ae_all_iff.2 ha] with x hx h
  exact ⟨hx,fun j hj => (hx.exacts j hj).and (h ⟨j,hj⟩)⟩

lemma pass_preserves {g : ℝ → ℝ} (hp : t.B.S.Physical g)
    (hg : t.B.Geometry) (hU : t.B.ShellInput t.M) (hl : 1 ≤ t.L)
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hc : ChangesAt t.B t.M t.n κ c C) (hb : 2 / (2:ℝ)^b ≤ t.B.h)
    (hd : ∀ i ∈ t.indices, t.covers i) (hj : j ∈ t.indices)
    (hx : t.InteriorCuts x) (hr : t.RegularInput κ c x)
    (hw : ∀ k, t.Works j (t.original x k)) (hs : x ∈ t.shells j)
    (gx : x ∈ t.guard b j) {a : R} (h : (x,a) ∈ t.passes c b j)
    (ha : t.exactAt c j x a) (hy : t.Typical κ c (t.change c j x a)) :
    t.preserves κ c p b j x (t.change c j x a) := by
  have hn := near_change hc hj ha
  unfold shells at hs
  rw [(hU.1.split _ hg.1 _ _ t.B.h j).2.2.2.2] at hs
  have hgood : t.change c j x a ∈ t.success j :=
    ⟨inner_near hg (fun k r z hr => (hn k r z hr).symm) hs.1,h.1⟩
  have he := same_weight hg hl hn hw (hy.joint j hgood) h.2.2
  exact ⟨hgood,by simp only [Ordered.mass,he],fun i hi hji =>
    earlier hp hg hU op hc hb hd hj hx ha gx h.2.1 hi hji
      (hr.typical.exacts i hi) (hy.exacts i hi)⟩

lemma preserve_set [IsProbabilityMeasure κ] {P : Measure Pairs} {g : ℝ → ℝ}
    (hp : t.B.S.Physical g) (hM : t.M.Law)
    (hg : t.B.Geometry) (hU : t.B.ShellInput t.M) (hl : 1 ≤ t.L)
    (op : Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hf : Ordered.FixedLaws P t.M.fresh t.weights (t.patch j))
    (hc : ChangesAt t.B t.M t.n κ c C) (hb : 2 / (2:ℝ)^b ≤ t.B.h)
    (hd : ∀ i ∈ t.indices, t.covers i) (hj : j ∈ t.indices)
    (hx : t.InteriorCuts x) (hr : t.RegularInput κ c x)
    (hw : ∀ k, t.Works j (t.original x k)) (h : x ∈ t.attempt κ c p b j) :
    ∃ H : Set R, MeasurableSet H ∧ ENNReal.ofReal (p/2) ≤ κ H ∧
      ∀ a ∈ H, t.preserves κ c p b j x (t.change c j x a) := by
  obtain ⟨Z,hZ,hz,h'⟩ := Radii.conull_meas (hr.changes j hj)
  let S := {a | (x,a) ∈ t.passes c b j}
  have hs : MeasurableSet S := measurable_prodMk_left (passes_meas hM hg hU hf hc hj b)
  refine ⟨S ∩ Z,hs.inter hZ,?_,fun a ha => pass_preserves hp hg hU hl op hc hb hd
    hj hx hr hw h.1.1 h.1.2 ha.1 (h' a ha.2).1 (h' a ha.2).2⟩
  exact le_trans (show ENNReal.ofReal (p/2) ≤ κ S from h.2)
    (measure_mono_ae (hz.mono fun _ ha hS => ⟨hS,ha⟩))

end Trial

end TetrominoDeposition.Sh.Swap
