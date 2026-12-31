/-
Le Chen. T:sh-order, I14f. J3 of L:sh-i14. J2 on decreasing dyadic levels. The count of
failed attempts uses the success sets alone. The exchange itself enters through J1. Book,
Chapter 20. The integration over the cuts follows Sh/Swap/Selection/Law of SQ2.
-/
module

public import TetrominoDeposition.Sh.UprightExchangeProofCancel
public import TetrominoDeposition.Sh.Swap.Selection.Slots
public import TetrominoDeposition.Sh.Swap.Selection.Changes
public import TetrominoDeposition.Sh.Swap.Selection.Survival
public import TetrominoDeposition.Exchange.Radii.Density
public import TetrominoDeposition.Exchange.Radii.Output

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Matching.Supply

open Exchange (Clock Pairs Cut cuts bulk_meas)
open Ordered
open Shells.Variables (radius)

variable {t : Swap.Trial} {A : Type} [MeasurableSpace A] {κ : Measure A} {C : ℝ}

/-- The integrals used by the changes and by the cancellation. -/
def Regular (t : Swap.Trial) : Prop :=
  IsFiniteMeasure t.volume ∧
  (∀ᵐ x ∂t.law, ∀ k, 0 ≤ (weights t x k).1 ∧ 0 ≤ (weights t x k).2) ∧
  Integrable (Ordered.mass (weights t)) t.law ∧ Integrable (signed (weights t)) t.law

/-- A density bound at each pair of bulk cuts passes to the joint law. -/
lemma integrate_cuts [IsProbabilityMeasure κ] (hm : t.M.Law) (_hv : IsFiniteMeasure t.volume)
    {f : Pairs × A → Pairs} (hf : Measurable f)
    (hd : ∀ o ∈ t.region ×ˢ t.region,
      ((t.M.fixed o).prod κ).map f ≤ ENNReal.ofReal C • t.M.fixed o) :
    (t.law.prod κ).map f ≤ ENNReal.ofReal C • t.law := by
  have hμ := hm.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Swap.Space.fresh; infer_instance
  have hs : ∀ᵐ o ∂t.volume, o ∈ t.region := ae_restrict_mem (bulk_meas _ _ _)
  have hr : ∀ᵐ o ∂t.volume.prod t.volume, o ∈ t.region ×ˢ t.region :=
    (Measure.quasiMeasurePreserving_fst.ae hs).and (Measure.quasiMeasurePreserving_snd.ae hs)
  let V := t.volume.prod t.volume
  have pa := (measurePreserving_prodAssoc V t.M.fresh κ).symm MeasurableEquiv.prodAssoc
  refine Measure.le_iff.mpr fun E hE => ?_
  change (((V.prod t.M.fresh).prod κ).map f) E ≤ (ENNReal.ofReal C • V.prod t.M.fresh) E
  rw [Measure.map_apply hf hE,← pa.measure_preimage (hf hE).nullMeasurableSet,
    Measure.prod_apply (pa.measurable (hf hE)),smul_apply,Measure.prod_apply hE,smul_eq_mul,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hE)]
  refine lintegral_mono_ae ?_
  filter_upwards [hr] with o ho
  have h := hd o ho E
  have pb := (measurePreserving_prodAssoc (Measure.dirac o) t.M.fresh κ).symm
    MeasurableEquiv.prodAssoc
  unfold Swap.Space.fixed at h
  rw [Measure.map_apply hf hE,← pb.measure_preimage (hf hE).nullMeasurableSet,
    smul_apply,smul_eq_mul,Measure.dirac_prod,Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left (pb.measurable (hf hE)),
    Measure.map_apply measurable_prodMk_left hE] at h
  exact h

/-- The density of the even weight is that of w, whatever its sign. -/
lemma even_density {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (w : Weights Ω) :
    weighted P (even (Ordered.mass w)) = weighted P w := by
  unfold weighted
  congr 1
  funext x
  rcases le_total 0 (Ordered.mass w x) with h | h
  · rw [even_mass h]
  · simp [Ordered.mass,even] at h ⊢
    simp [Real.sqrt_eq_zero_of_nonpos h,h]

variable {p : ℝ} {b : ℕ}

abbrev size (t : Swap.Trial) := dyadicCount t.n t.B.ρ

/-- One candidate for each retained slot, with nothing to exchange. -/
def grid (t : Swap.Trial) (κ : Measure A) (c : Swap.Changes A) (p : ℝ) (b : ℕ)
    {J : ℕ} (idx : Fin J → Fin b → Fin (size t)) : Blocks Pairs Unit J b where
  atRadius j k := plain (Ordered.mass (weights t))
    (success t (Exchange.Radii.level t.B.ρ t.n (idx j k)))
  trial j k := attempt t κ c p b (Exchange.Radii.level t.B.ρ t.n (idx j k))

/-- A deterministic choice in the blocks is a spaced list. -/
lemma select_spaced (hh : 0 < t.B.h) (hb : 0 < b) (hsep : 2 / (2:ℝ)^b ≤ t.B.h) {J : ℕ}
    {idx : Fin J → Fin b → Fin (size t)}
    (hs : ∀ i j, i < j → ∀ a k, (idx i a).val + b ≤ (idx j k).val) (a : Fin J → Fin b) :
    t.spaced (List.ofFn fun i => Exchange.Radii.level t.B.ρ t.n (idx i (a i))) := by
  refine ⟨fun j hj => ?_,List.pairwise_ofFn.mpr fun i j hij => ?_⟩
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact Exchange.Radii.level_mem (ρ := t.B.ρ) (n := t.n) (idx i (a i))
  · have h := Exchange.Radii.level_gap (ρ := t.B.ρ) (n := t.n) (hs i j hij (a i) (a j))
    refine ⟨by omega,?_⟩
    have h2 : (2:ℝ) ≤ t.B.h * 2^b := (div_le_iff₀ (by positivity)).mp hsep
    have h3 := pow_le_pow_right₀ (one_le_two (α := ℝ)) h
    rw [pow_add] at h3
    unfold radius
    have h4 : (0:ℝ) < 2^(Exchange.Radii.level t.B.ρ t.n (idx j (a j))) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hh.le]

/-- J1 cancels on the stopped event of the list which J2 selects. The
bound of its complement is the one of the ordered selection. -/
lemma signed_bound {c : Swap.Changes A} {θ T Z : ℝ} [IsProbabilityMeasure κ]
    (hM : t.M.Law) (hh : 0 < t.B.h)
    (hr : Regular t) (hz : t.volume univ ≠ 0) (hf : First t)
    (hb : 0 < b) (hsep : 2 / (2:ℝ)^b ≤ t.B.h) (hsize : 10*b ≤ size t)
    (hp : 0 < p) (hC : 0 < C) (hc : Swap.ChangesAt t.B t.M t.n κ c C)
    (hd : ∀ o ∈ t.region ×ˢ t.region, ∀ j ∈ t.indices,
      ((t.M.fixed o).prod κ).map (uncurry (t.change c j)) ≤ ENNReal.ofReal C • t.M.fixed o)
    (hcr : Creates t κ c p b Z) (hθ : 1 < θ) (hk : (θ-1)*(C/(p/2)) ≤ 1/2) (hZ : 0 ≤ Z)
    (hm : (∫ x, Ordered.mass (weights t) x ∂t.law) ≤ T^2) :
    |∫ x, signed (weights t) x ∂t.law| ≤ bulkError (size t / (2*b)) θ T Z := by
  have hμ := hM.1
  have hν : IsProbabilityMeasure t.M.fresh := by unfold Swap.Space.fresh; infer_instance
  have hv := hr.1
  have hlaw : IsFiniteMeasure t.law := by unfold Swap.Trial.law jointLaw; infer_instance
  let w := Ordered.mass (weights t)
  have hw₀ : ∀ᵐ x ∂t.law, 0 ≤ w x := hr.2.1.mono fun x hx =>
    mul_nonneg (add_nonneg (hx _).1 (hx _).2) (add_nonneg (hx _).1 (hx _).2)
  have hint : Integrable (Ordered.mass (even w)) t.law :=
    hr.2.2.1.congr (hw₀.mono fun x hx => (even_mass hx).symm)
  obtain ⟨_,_,idx,_,hs,hin⟩ := slots hb hsize
  let J := size t / (2*b)
  let jx := fun (i : Fin J) (a : Fin b) => Exchange.Radii.level t.B.ρ t.n (idx i a)
  have hj (i : Fin J) (a : Fin b) : jx i a ∈ t.indices :=
    Exchange.Radii.level_mem (ρ := t.B.ρ) (n := t.n) (idx i a)
  have gap (i j : Fin J) (hij : i < j) (a k : Fin b) : jx j k + b ≤ jx i a :=
    Exchange.Radii.level_gap (ρ := t.B.ρ) (n := t.n) (i := idx i a) (j := idx j k) (hs i j hij a k)
  obtain ⟨o,ho⟩ : ∃ o, o ∈ t.region := by
    have : NeBot (ae t.volume) := ae_neBot.mpr fun h => hz (by rw [h]; rfl)
    have hs : ∀ᵐ o ∂t.volume, o ∈ t.region := ae_restrict_mem (bulk_meas _ _ _)
    exact hs.exists
  have hsm (i : Fin J) (a : Fin b) : MeasurableSet (success t (jx i a)) :=
    ((hf (o,o) ⟨ho,ho⟩ [] ⟨by simp,.nil⟩).1 _ (hj i a)).1
  let D := grid t κ c p b idx
  let ν : Measure Unit := Measure.dirac ()
  obtain ⟨ha,U,hU,herr,hx⟩ := hcr
  have hfix (i : Fin J) (a : Fin b) : FixedLaws t.law ν (even w) (D.atRadius i a) :=
    plain_laws w (hsm i a)
  have ht (i : Fin J) (a : Fin b) : MeasurableSet (D.trial i a) := ha _ (hj i a)
  have hg (i : Fin J) (a : Fin b) : Ordered.good ν (D.atRadius i a) = success t (jx i a) :=
    plain_good ν w _
  have laws : BlockLaws t.law ν (even w) D U (C / (p/2)) := by
    refine ⟨hfix,fun _ _ _ _ _ => plain_nested _ _ _,ht,hU,fun x h => ?_,fun j k => ?_⟩
    · exact Swap.Supply.retained (ρ := t.B.ρ) (n := t.n) (attempt t κ c p b) x idx hin
        (Swap.Supply.slot_count hb hsize) (hx x h).1
    · obtain ⟨pts,H⟩ := (hc _ (hj j k)).1
      have hm' : Measurable (uncurry (t.change c (jx j k))) :=
        Exchange.Radii.moved_meas
          (Exchange.Radii.lens_meas (A := t.T) t.M.translates hM.2.2.2.1)
          (Exchange.Radii.back_meas (A := t.T) t.M.translates hM.2.2.2.1) H.meas
      refine Swap.Supply.change_pair hfix ht hU (half_pos hp) hint hm'
        (integrate_cuts hM hv hm' fun o ho => hd o ho _ (hj j k)) ?_
      rintro x ⟨h,h'⟩
      obtain ⟨Y,hY,hy,hout⟩ := (hx x h).2 _ (hj j k) h'
      refine ⟨Y,hY,hy,fun y hmem => ?_⟩
      obtain ⟨hyes,heq,hearlier⟩ := hout y hmem
      refine ⟨?_,(hg j k).symm ▸ hyes,fun i hij a => ?_⟩
      · have heq' : w (uncurry (t.change c (jx j k)) (x,y)) = w x := heq
        simp only [Ordered.mass,even,heq']
      · have hprev := hearlier _ (hj i a) (gap i j hij a k)
        rw [hg]
        exact ⟨hprev.1.symm,hprev.2.symm⟩
  obtain ⟨a,-,hfail⟩ := Swap.Supply.pick_list hb (div_pos hC (half_pos hp)) hθ hk
    (ae_of_all _ fun x k => ⟨Real.sqrt_nonneg _,le_rfl⟩)
    ((integrable_zero _ _ _).congr (ae_of_all _ fun x => (even_signed w x).symm)) hint laws
  have hsp := select_spaced hh hb hsep hs a
  obtain ⟨hE,hsign⟩ := failure_mass hM hf hv hz hr.2.1 hr.2.2.1 hr.2.2.2 hsp
  have he : stopped ν (D.select a) = stopped t.M.fresh
      ((List.ofFn fun i => jx i (a i)).map (patch t)) := by
    ext x
    rw [stopped_iff,stopped_iff]
    simp only [Blocks.select,List.mem_ofFn,List.mem_map,exists_exists_eq_and,hg]
    rfl
  rw [even_density,he] at hfail
  rw [← weighted_real hE.compl hr.2.1 hr.2.2.1] at hsign
  have h₁ : (weighted t.law (weights t)).real Uᶜ ≤ Z := by
    rw [measureReal_def,weighted,withDensity_apply _ hU.compl]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top herr).trans_eq (ENNReal.toReal_ofReal hZ)
  have h₂ : (weighted t.law (weights t)).real univ ≤ T^2 := by
    rw [weighted_real MeasurableSet.univ hr.2.1 hr.2.2.1,setIntegral_univ]
    exact hm
  exact hsign.trans (hfail.trans (add_le_add h₁ (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num))
      (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (zero_le_one.trans hθ.le) _)))
    (Real.exp_pos _).le)))

end TetrominoDeposition.Sh.Upright.Matching.Supply
