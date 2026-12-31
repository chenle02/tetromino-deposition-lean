/-
Le Chen. T:sh-order, I14e. J2 of L:sh-i14. Measurable attempts, and the tests at the
larger radii after a change. Book, Chapter 20. Follows Sh/Swap/{Tests,Earlier,Renew,Almost} of
the square.
-/
module

public import TetrominoDeposition.Sh.UprightCreationProofAway

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Matching

open Shells
open Exchange (Pairs Cut Operations OperationLaws)
open Exchange.Radii (conull_meas)
open Shells.Variables (radius side)
open Swap (Changes ChangesAt)

variable {t : Swap.Trial} {R : Type} [MeasurableSpace R] {κ : Measure R}
  {c : Changes R} {C p : ℝ} {j i b : ℕ} {x y : Pairs} {G : Set Pairs} {τ : Measure Cut}

/-- The laws of J1 at one pair of cuts, for any pair. -/
lemma laws_at (hcmp : Windows.Comparison) (hM : t.M.Law) (hg : t.B.Geometry)
    (hU : t.B.ShellInput t.M)
    (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (laws : ∀ τ : Measure Cut, IsProbabilityMeasure τ →
      OperationLaws t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T) t.M.μ τ)
    (o : Cut × Cut) (j : ℕ) :
    Ordered.FixedLaws (t.M.fixed o) t.M.fresh (weights t) (patch t j) :=
  fixed hcmp hM hg hU.1 op o (Swap.Space.at_pair hM.1 op laws o) j

lemma copy_of (hM : t.M.Law) {E : Type*} [MeasurableSpace E] {z : E → Pairs}
    (hz : Measurable z) (k : Bool) :
    Copy (data t k) t.M (fun x => side k (z x).2) (fun x => side k (z x).1) where
  law := hM
  clock := by cases k; exact hz.snd.snd; exact hz.snd.fst
  cut := by cases k; exact hz.fst.snd; exact hz.fst.fst

/-- The test K of E:sh-exchange-3, jointly in the clocks and the change. -/
def passes (t : Swap.Trial) (c : Changes R) (b j : ℕ) : Set (Pairs × R) :=
  {z | let y := t.change c j z.1 z.2
       y ∈ Ordered.safe t.M.fresh (patch t j) ∧ y ∈ t.guard b j ∧ diagonal t j z.1 y}

lemma passes_meas {P : Measure Pairs} (hM : t.M.Law) (hg : t.B.Geometry)
    (hU : t.B.ShellInput t.M) (hf : Ordered.FixedLaws P t.M.fresh (weights t) (patch t j))
    (hc : ChangesAt t.B t.M t.n κ c C) (hj : j ∈ t.indices) (b : ℕ) :
    MeasurableSet (passes t c b j) := by
  have hm := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Swap.Space.fresh; infer_instance
  obtain ⟨_,H⟩ := (hc j hj).1
  have h := Swap.Trial.change_meas hM H.meas
  exact ((Ordered.safe_meas hf).preimage h).inter
    (((Swap.Trial.guard_meas hM hg hU b j).preimage h).inter (Graphical.test_forall fun k =>
      (copy_of hM measurable_fst k).arrays_meas (copy_of hM h k) _))

lemma attempt_meas [IsProbabilityMeasure κ] {P : Measure Pairs}
    (hM : t.M.Law) (hg : t.B.Geometry) (hU : t.B.ShellInput t.M)
    (hf : Ordered.FixedLaws P t.M.fresh (weights t) (patch t j))
    (hc : ChangesAt t.B t.M t.n κ c C) (hj : j ∈ t.indices) (b : ℕ) (p : ℝ) :
    MeasurableSet (attempt t κ c p b j) := by
  have hm := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Swap.Space.fresh; infer_instance
  exact ((Swap.Trial.shells_meas hM hg hU j).inter (Swap.Trial.guard_meas hM hg hU b j)).inter
    (measurableSet_le measurable_const (Ordered.measurable_chance (ρ := κ)
      (passes_meas hM hg hU hf hc hj b)))

lemma safe_reads (hf : ∀ v, (patch t j).fill x v = (patch t j).fill y v) :
    x ∈ Ordered.safe t.M.fresh (patch t j) ↔ y ∈ Ordered.safe t.M.fresh (patch t j) := by
  simp only [Ordered.safe,mem_ofPred_eq,hf]

/-! ### The inputs outside a null set -/

structure Typical (t : Swap.Trial) (κ : Measure R) (c : Changes R) (x : Pairs) : Prop where
  exacts : ∀ j ∈ t.indices, ∀ᵐ a ∂κ, t.exactAt c j x a
  joint : ∀ j, x ∈ success t j → x ∈ (patch t j).joint
  fill : ∀ j, t.Filled j x
  pure : Pure x

structure RegularInput (t : Swap.Trial) (κ : Measure R) (c : Changes R) (x : Pairs) :
    Prop where
  typical : Typical t κ c x
  changes : ∀ j ∈ t.indices, ∀ᵐ a ∂κ, t.exactAt c j x a ∧ Typical t κ c (t.change c j x a)

lemma pure_joint [IsProbabilityMeasure τ] (hM : t.M.Law) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, Pure x := by
  have hm := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Swap.Space.fresh; infer_instance
  have h := Measure.ae_ae_of_ae_prod (pure_ae hM ((0,0),(0,0)))
  rw [ae_dirac_eq] at h
  have h' : ∀ᵐ X ∂t.M.μ.prod t.M.μ, Pure (((0,0),(0,0)),X) := h
  exact Measure.quasiMeasurePreserving_snd.ae h'

/-- On a success the event J holds, by absolute continuity at fixed cuts. -/
lemma joint_ae [IsProbabilityMeasure τ] (hM : t.M.Law)
    (hf : ∀ o, Ordered.FixedLaws (t.M.fixed o) t.M.fresh (weights t) (patch t j)) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, x ∈ success t j → x ∈ (patch t j).joint := by
  have hm := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Swap.Space.fresh; infer_instance
  have h0 := hf ((0,0),(0,0))
  have hs : MeasurableSet {x | x ∈ success t j → x ∈ (patch t j).joint} :=
    Graphical.test_imp h0.good_meas h0.joint_meas
  refine (Measure.ae_prod_iff_ae_ae hs).2 (ae_of_all _ fun o => ?_)
  have h := Measure.ae_ae_of_ae_prod (hf o).good_joint
  rw [ae_dirac_eq] at h
  exact h

lemma typical_ae [IsProbabilityMeasure τ] [IsProbabilityMeasure κ]
    (hM : t.M.Law) (hg : t.B.Geometry)
    (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (law : OperationLaws t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T) t.M.μ τ)
    (hf : ∀ j o, Ordered.FixedLaws (t.M.fixed o) t.M.fresh (weights t) (patch t j))
    (hc : ChangesAt t.B t.M t.n κ c C) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, Typical t κ c x := by
  have hm := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Swap.Space.fresh; infer_instance
  have hx (j : t.indices) := Swap.Trial.exact_ae (j := j) hM hg op law hc j.2
  have hy (j : ℕ) := Measure.ae_ae_of_ae_prod (law.fresh (t.B.hole j))
  filter_upwards [ae_all_iff.2 hx,ae_all_iff.2 fun j => joint_ae hM (hf j),ae_all_iff.2 hy,
    pure_joint hM] with x h₁ h₂ h₃ h₄
  exact ⟨fun j hj => h₁ ⟨j,hj⟩,h₂,h₃,h₄⟩

lemma regular_ae [IsProbabilityMeasure τ] [IsProbabilityMeasure κ]
    (hM : t.M.Law) (hc : ChangesAt t.B t.M t.n κ c C)
    (ht : ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, Typical t κ c x) :
    ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, RegularInput t κ c x := by
  have hm := hM.1
  have ha (j : t.indices) : ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, ∀ᵐ a ∂κ,
      Typical t κ c (t.change c j x a) := by
    obtain ⟨_,H⟩ := (hc j j.2).1
    have hd := Swap.Trial.change_law (j := j) hM hc j.2 (τ.prod τ)
    exact Measure.ae_ae_of_ae_prod (ae_of_ae_map (Swap.Trial.change_meas hM H.meas).aemeasurable
      ((Measure.absolutelyContinuous_of_le_smul hd).ae_le ht))
  filter_upwards [ht,ae_all_iff.2 ha] with x hx h
  exact ⟨hx,fun j hj => (hx.exacts j hj).and (h ⟨j,hj⟩)⟩

/-! ### Larger radii -/

lemma attempts_iff (hg : t.B.Geometry) (hU : t.B.ShellInput t.M)
    (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hc : ChangesAt t.B t.M t.n κ c C) (hj : j ∈ t.indices) (hd : t.covers j)
    (hx : t.InteriorCuts x) (hx' : Pure x) (hy' : Pure y)
    (h₁ : ∀ᵐ a ∂κ, t.exactAt c j x a ∧ Pure (t.change c j x a))
    (h₂ : ∀ᵐ a ∂κ, t.exactAt c j y a ∧ Pure (t.change c j y a))
    (hf : ∀ v, (patch t j).fill x v = (patch t j).fill y v)
    (hi : x ∈ t.inner j ↔ y ∈ t.inner j) :
    x ∈ attempt t κ c p b j ↔ y ∈ attempt t κ c p b j := by
  refine and_congr (and_congr (Swap.Trial.shell_reads hg hU op hd hf hi)
    (Swap.Trial.guard_reads hg op hd hf b)) ?_
  suffices κ {a | (x,a) ∈ passes t c b j} = κ {a | (y,a) ∈ passes t c b j} from
    iff_of_eq (congrArg (ENNReal.ofReal (p/2) ≤ ·) this)
  apply measure_congr
  filter_upwards [h₁,h₂] with a ha ha'
  obtain ⟨_,H⟩ := (hc j hj).1
  have hf' : ∀ v, (patch t j).fill (t.change c j x a) v =
      (patch t j).fill (t.change c j y a) v := by
    rw [ha.1.1,ha'.1.1]
    exact Exchange.Radii.change_outside t.M.translates op (by unfold radius; positivity)
      (show t.B.h < 1/2 by linarith [hg.2.2.1.2]) (sq_nonneg _) H hf a
  refine and_congr (safe_reads hf') (and_congr (Swap.Trial.guard_reads hg op hd hf' b) ?_)
  refine forall_congr' fun k => ?_
  have h := arrays_off op hx hx' hy' hg hf k
  have h' := arrays_off op (show t.InteriorCuts (t.change c j x a) from hx) ha.2 ha'.2 hg hf' k
  simp only [Arrays,h.1,h.2,h'.1,h'.2]

lemma earlier {g : ℝ → ℝ} (hp : t.B.S.Physical g) (hg : t.B.Geometry)
    (hU : t.B.ShellInput t.M)
    (op : Exchange.Operations t.M.C t.T G (t.M.swap t.T) (t.M.fill t.T))
    (hc : ChangesAt t.B t.M t.n κ c C) (hb : 2 / (2:ℝ)^b ≤ t.B.h)
    (hd : ∀ i ∈ t.indices, t.covers i) (hj : j ∈ t.indices)
    (hx : t.InteriorCuts x) {a : R} (ha : t.exactAt c j x a)
    (hx' : Pure x) (hy' : Pure (t.change c j x a))
    (gx : x ∈ t.guard b j) (gy : t.change c j x a ∈ t.guard b j)
    (hi : i ∈ t.indices) (hji : j+b ≤ i)
    (h₁ : ∀ᵐ v ∂κ, t.exactAt c i x v ∧ Pure (t.change c i x v))
    (h₂ : ∀ᵐ v ∂κ, t.exactAt c i (t.change c j x a) v ∧
      Pure (t.change c i (t.change c j x a) v)) :
    (t.change c j x a ∈ success t i ↔ x ∈ success t i) ∧
    (t.change c j x a ∈ attempt t κ c p b i ↔ x ∈ attempt t κ c p b i) := by
  obtain ⟨_,H⟩ := (hc j hj).1
  have hf : ∀ v, (patch t i).fill x v = (patch t i).fill (t.change c j x a) v := by
    rw [ha.1]
    exact Exchange.Radii.output_fills t.M.translates op H (sq_nonneg _)
      (Swap.Trial.contain hp hg hb hji) (x,a)
  rw [Swap.Trial.guard_eq] at gx gy
  have he : x ∈ t.inner i ↔ t.change c j x a ∈ t.inner i := by
    refine Exchange.Radii.inside_kept (hd j hj).1 (J := t.higher b j) ⟨hi,hji⟩
      (Exchange.Radii.view_regular t.M.translates t.T x)
      (Exchange.Radii.view_regular t.M.translates t.T _) (fun k r q hr => ?_) gx gy
    rw [ha.1]
    exact (Exchange.Radii.output_far t.M.translates H (x,a) k fun h => hr ⟨h.1,h.2.1⟩).symm
  exact ⟨(and_congr he (safe_reads hf)).symm,
    (attempts_iff hg hU op hc hi (hd i hi) hx hx' hy' h₁ h₂ hf he).symm⟩

end TetrominoDeposition.Sh.Upright.Matching
