/-
Le Chen. Independence of the events of the four strips at radii of one parity. Book,
Chapter 16 (P:tt-exchange). Two strips of one parity meet at most in a single time. Each clock
is replaced by its launches in the strip, and these are functions of the counts in disjoint
regions.
-/
module

public import TetrominoDeposition.Exchange.Radii.ParityTarget
public import TetrominoDeposition.Cell.DisjointRegions
public import TetrominoDeposition.Cell.PairExchange
public import TetrominoDeposition.Shells.Insertion.SplitSide
public import TetrominoDeposition.Shells.Selected.PatchParity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Selected
open Cell (AxisZ RecordZ Tag Copies ClockField Observation region clocksOf stored)
open Graphical (Counts Time regular regular_ae ring)

section Product

variable {ι Ω Ω' β γ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} {Q : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Independent families on two independent spaces, taken together. -/
lemma indep_prod {f : ι → Ω → β} {g : ι → Ω' → γ} (mf : ∀ i, Measurable (f i))
    (mg : ∀ i, Measurable (g i)) (hf : iIndepFun f P) (hg : iIndepFun g Q) :
    iIndepFun (fun i (w : Ω × Ω') => (f i w.1,g i w.2)) (P.prod Q) := by
  have pf (i : ι) : IsProbabilityMeasure (P.map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (mf i).aemeasurable).mpr inferInstance
  have pg (i : ι) : IsProbabilityMeasure (Q.map (g i)) :=
    (Measure.isProbabilityMeasure_map_iff (mg i).aemeasurable).mpr inferInstance
  have hm (i : ι) : Measurable fun w : Ω × Ω' => (f i w.1,g i w.2) :=
    ((mf i).comp measurable_fst).prodMk ((mg i).comp measurable_snd)
  have hF : Measurable fun x i => f i x := Measurable.of_eval mf
  have hG : Measurable fun x i => g i x := Measurable.of_eval mg
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable]
  have he := (measurePreserving_arrowProdEquivProdArrow β γ ι (fun i => P.map (f i))
    fun i => Q.map (g i)).symm
  have h₁ : (fun i => (P.prod Q).map fun w : Ω × Ω' => (f i w.1,g i w.2)) =
      fun i => (P.map (f i)).prod (Q.map (g i)) :=
    funext fun i => (Measure.map_prod_map P Q (mf i) (mg i)).symm
  rw [h₁,← he.map_eq,← hf.map_fun_eq_pi_map fun i => (mf i).aemeasurable,
    ← hg.map_fun_eq_pi_map fun i => (mg i).aemeasurable,Measure.map_prod_map P Q hF hG,
    Measure.map_map he.measurable (hF.prodMap hG)]
  rfl

end Product

/-- The launches of a half at the times a < t ≤ b. -/
def thin (a b : Time) (d : Observation → ℕ) : RecordZ :=
  fun p t => if t ≤ a then 0 else (d (p,a,min t b):ℤ)

lemma thin_meas (a b : Time) : Measurable (thin a b) := by
  refine Measurable.of_eval fun p => Measurable.of_eval fun t => ?_
  unfold thin
  split_ifs
  · exact measurable_const
  · exact (measurable_of_countable _).comp (measurable_pi_apply _)

lemma good_zero : GoodHalf 0 := by
  refine ⟨fun _ _ => 0,fun _ => false,fun i => ⟨rfl,monotone_const,?_,fun T => ?_,?_⟩,?_⟩
  · exact IsCadlag.const
  · exact finite_empty.subset fun t ht => absurd ht.2.2 (Nat.not_lt_zero _)
  · exact fun t ht => absurd ht.2 (Nat.not_lt_zero _)
  · funext p t
    rcases p with ⟨i,e⟩
    cases e <;> simp [Cell.storeField,Cell.fieldOf,Cell.stream,Cell.splitAt,Cell.splitCount,
      Cell.hits]

lemma zero_jump (t : Time) (z : Tag) : ¬ HalfJump 0 t z := fun h => Nat.not_lt_zero _ h.2

/-- The thinned half is regular, with the launches of the window only. -/
lemma thin_good {a b : Time} (hab : a ≤ b) {n : Counts} (hn : regular n) (c : Cell.Bits) :
    let x := Cell.storeField (Cell.fieldOf n c)
    let y := thin a b (region (fun _ => Ioc a b) (Cell.fieldOf n c))
    GoodHalf y ∧ ∀ t z, HalfJump y t z ↔ (a < t ∧ t ≤ b) ∧ HalfJump x t z := by
  intro x y
  have hx : GoodHalf x := ⟨n,c,hn,rfl⟩
  have hs : SafePair 0 x := ⟨good_zero,hx,fun t z _ h => absurd h (zero_jump t z)⟩
  have hy : (patchChain [fun _ => a,fun _ => b] (0,x)).1 = y := by
    funext p t
    have hm : Monotone (Cell.fieldOf n c p) := ((Cell.decomposition n hn c).2 p.2).1 p.1 |>.2.1
    have hl : min (min t a) b = min t a := min_eq_left ((min_le_right t a).trans hab)
    simp only [patchChain,comp_apply,id_eq,Cell.halfSwap,Cell.splice,patchHorizon,
      Pi.zero_apply,hl,sub_self,add_zero,zero_add]
    change _ = if t ≤ a then (0:ℤ) else (region (fun _ => Ioc a b) (Cell.fieldOf n c)
      (p,a,min t b):ℤ)
    split_ifs with ht
    · rw [min_eq_left ht,min_eq_left (ht.trans hab)]
      ring
    · have h₁ := le_min (not_le.mp ht).le hab
      have h₂ : region (fun _ => Ioc a b) (Cell.fieldOf n c) (p,a,min t b) =
          Cell.fieldOf n c p (min t b) - Cell.fieldOf n c p a :=
        ite_eq_left ⟨h₁,Ioc_subset_Ioc_right (min_le_right t b)⟩
      rw [h₂,Nat.cast_sub (hm h₁),min_eq_right (not_le.mp ht).le]
      simp only [x,Cell.storeField]
  obtain ⟨h₁,h₂,-⟩ := safe_chain hs [fun _ => a,fun _ => b]
  rw [hy] at h₁ h₂
  refine ⟨h₁.1,fun t z => ?_⟩
  rw [h₂]
  have hf : patchFlip t z.1 [fun _ => a,fun _ => b] ↔ a < t ∧ t ≤ b := by
    simp only [patchFlip,not_false_eq_true,ite_prop_iff_or,and_true,and_false,or_false]
    by_cases ha : t ≤ a
    · simp [ha,ha.trans hab]
    · simp [ha,not_le.mp ha]
  by_cases h : a < t ∧ t ≤ b
  · rw [ite_eq_left (hf.mpr h),and_iff_right h]
  · rw [ite_eq_right (mt hf.mp h)]
    exact iff_of_false (zero_jump t z) fun hh => h hh.1

/-- The two halves of one clock. -/
abbrev Halves := (Observation → ℕ) × (Observation → ℕ)

def thinAxis (a b : Time) : Halves → AxisZ := Prod.map (thin a b) (thin a b)

/-- A clock and its thinned clock have the same launches in the strip. -/
lemma thin_strip {r : ℝ} (hr : 0 < r) {n m : Counts} (hn : regular n) (hm : regular m)
    (c d : Cell.Bits) (qn : ∀ i, ¬ ring n i (r/2).toNNReal) (qm : ∀ i, ¬ ring m i (r/2).toNNReal) :
    let X : AxisZ := (Cell.storeField (Cell.fieldOf n c),Cell.storeField (Cell.fieldOf m d))
    let R := region fun _ => Ioc (r/2).toNNReal (2*r).toNNReal
    let Y := thinAxis (r/2).toNNReal (2*r).toNNReal (R (Cell.fieldOf n c),R (Cell.fieldOf m d))
    RegularAxis Y ∧ ∀ t, r/2 ≤ |t| → |t| ≤ 2*r → ∀ z, Launch X t z ↔ Launch Y t z := by
  intro X R Y
  have hab : (r/2).toNNReal ≤ (2*r).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
  have h₁ := thin_good hab hn c
  have h₂ := thin_good hab hm d
  refine ⟨h₁.1.axis h₂.1,fun t l u z => ?_⟩
  have key {k : Counts} (hk : regular k) (e : Cell.Bits)
      (q : ∀ i, ¬ ring k i (r/2).toNNReal) : HalfJump (Cell.storeField (Cell.fieldOf k e))
        |t|.toNNReal z ↔ HalfJump (thin (r/2).toNNReal (2*r).toNNReal (R (Cell.fieldOf k e)))
          |t|.toNNReal z := by
    rw [(thin_good hab hk e).2]
    refine ⟨fun h => ⟨⟨?_,Real.toNNReal_le_toNNReal u⟩,h⟩,And.right⟩
    refine (Real.toNNReal_le_toNNReal l).lt_of_ne fun he => ?_
    exact q z.1 (he ▸ ((patch_jump hk e _ z).mp h).1)
  by_cases ht : 0 < t
  · simp only [Launch,ite_eq_left ht]
    exact key hn c qn
  · simp only [Launch,ite_eq_right ht]
    exact key hm d qm

/-- Events of pairs of clocks are traces of events of pairs of records. -/
lemma event_trace {E : Set (Clock × Clock)} (h : MeasurableSet E) :
    ∃ A : Set Copies, MeasurableSet A ∧ Prod.map Subtype.val Subtype.val ⁻¹' A = E := by
  have he : (inferInstance : MeasurableSpace (Clock × Clock)) =
      MeasurableSpace.comap (Prod.map Subtype.val Subtype.val)
        (inferInstance : MeasurableSpace Copies) := by
    change MeasurableSpace.prod _ _ = MeasurableSpace.comap _ (MeasurableSpace.prod _ _)
    simp only [MeasurableSpace.prod,MeasurableSpace.comap_sup,MeasurableSpace.comap_comp]
    exact congrArg₂ _ MeasurableSpace.comap_comp MeasurableSpace.comap_comp
  have h' : MeasurableSet[MeasurableSpace.comap (Prod.map Subtype.val Subtype.val)
      (inferInstance : MeasurableSpace Copies)] E := by
    rw [← he]
    exact h
  exact h'

lemma strip_apart {k l : ℕ} (h : l+2 ≤ k) :
    Disjoint (Ioc (Variables.radius k/2).toNNReal (2*Variables.radius k).toNNReal)
      (Ioc (Variables.radius l/2).toNNReal (2*Variables.radius l).toNNReal) := by
  have h₁ : (2*Variables.radius l).toNNReal ≤ (Variables.radius k/2).toNNReal := by
    refine Real.toNNReal_le_toNNReal ?_
    have h₂ : (2:ℝ)^(l+2) ≤ 2^k := pow_le_pow_right₀ one_le_two h
    rw [pow_add] at h₂
    unfold Variables.radius
    linarith
  exact disjoint_left.mpr fun t ht hu => (ht.1.trans_le (hu.2.trans h₁)).false

theorem paritySupply : ParitySupply := by
  classical
  intro α μ _ N B h m l E hl hE hs c
  let a i := (Variables.radius (l i)/2).toNNReal
  let b i := (2*Variables.radius (l i)).toNNReal
  have hr i : 0 < Variables.radius (l i) := by unfold Variables.radius; positivity
  let p (i : Fin m) : Prop := i.val % 2 = c.val
  let A (i : Fin m) (_ : Tag) : Set Time := if p i then Ioc (a i) (b i) else ∅
  have hA (z : Tag) : Pairwise fun i j => Disjoint (A i z) (A j z) := by
    have key {i j : Fin m} (hij : i < j) (hi : p i) (hj : p j) :
        Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j)) := by
      have h₀ : i.val < j.val := hij
      have hk : i.val+1 < m := by omega
      have h₁ : l ⟨i.val+1,hk⟩ < l i := hl (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      have h₂ : l j < l ⟨i.val+1,hk⟩ := hl (show i.val+1 < j.val by
        have h₃ : i.val % 2 = c.val := hi
        have h₄ : j.val % 2 = c.val := hj
        omega)
      exact strip_apart (by omega)
    intro i j hij
    change Disjoint (ite _ _ _) (ite _ _ _)
    split_ifs with hi hj
    · rcases lt_or_gt_of_ne hij with hlt | hlt
      exacts [key hlt hi hj,(key hlt hj hi).symm]
    all_goals simp
  let D (i : Fin m) := region (A i) ∘ clocksOf N B
  have mD i : Measurable (D i) := (Cell.region_meas _).comp (Cell.clocks_meas h.clocks)
  have iD : iIndepFun D μ := Cell.regions_independent h.clocks hA
  let D₂ (i : Fin m) (w : Clock × Clock) := (D i w.1,D i w.2)
  have mD₂ i : Measurable (D₂ i) := (mD i).prodMap (mD i)
  have iD₂ : iIndepFun D₂ (μ.prod μ) := indep_prod mD mD iD iD
  let D₄ (i : Fin m) (w : (Clock × Clock) × Clock × Clock) := (D₂ i w.1,D₂ i w.2)
  have mD₄ i : Measurable (D₄ i) := (mD₂ i).prodMap (mD₂ i)
  have iD₄ : iIndepFun D₄ ((μ.prod μ).prod (μ.prod μ)) := indep_prod mD₂ mD₂ iD₂ iD₂
  let f := Prod.map (stored N B) (stored N B)
  have hst := Cell.stored_meas h.clocks
  have mf : Measurable f := hst.prodMap hst
  let V : Clock × Clock → Copies := Prod.map Subtype.val Subtype.val
  have mV : Measurable V := measurable_subtypeVal.prodMap measurable_subtypeVal
  have hlaw : (μ.prod μ).map V = ((μ.prod μ).prod (μ.prod μ)).map (Prod.map f f) := by
    rw [← Measure.map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal,h.law,
      Measure.map_prod_map _ _ hst hst,Measure.map_prod_map _ _ mf mf]
  choose T mT hT using fun i => event_trace (hE i)
  let U (i : Fin m) : Set Copies := if p i then T i else ∅
  have mU i : MeasurableSet (U i) := by
    change MeasurableSet (ite _ _ _)
    split_ifs
    exacts [mT i,MeasurableSet.empty]
  have hU i : V ⁻¹' U i = if p i then E i else ∅ := by
    change V ⁻¹' (ite _ _ _) = _
    split_ifs
    exacts [hT i,preimage_empty]
  let G (i : Fin m) : Halves × Halves → Copies :=
    Prod.map (thinAxis (a i) (b i)) (thinAxis (a i) (b i))
  have mG i : Measurable (G i) := by
    have hh := (thin_meas (a i) (b i)).prodMap (thin_meas (a i) (b i))
    exact hh.prodMap hh
  have hq : ∀ᵐ x ∂μ, regular (N x) ∧ ∀ i z, ¬ ring (N x) z (a i) :=
    (regular_ae h.clocks.1).and (ae_all_iff.mpr fun i => ae_all_iff.mpr fun z =>
      Cell.quiet_at h.clocks.1 z _)
  have hq₂ : ∀ᵐ w ∂μ.prod μ, (regular (N w.1) ∧ ∀ i z, ¬ ring (N w.1) z (a i)) ∧
      regular (N w.2) ∧ ∀ i z, ¬ ring (N w.2) z (a i) :=
    (Measure.quasiMeasurePreserving_fst.ae hq).and (Measure.quasiMeasurePreserving_snd.ae hq)
  have hae : ∀ᵐ w ∂(μ.prod μ).prod (μ.prod μ), ∀ i,
      Prod.map f f w ∈ U i ↔ D₄ i w ∈ G i ⁻¹' U i := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hq₂,
      Measure.quasiMeasurePreserving_snd.ae hq₂] with w h₁ h₂ i
    by_cases hi : p i
    swap
    · have h₀ : U i = ∅ := ite_eq_right hi
      rw [h₀]
      exact Iff.rfl
    have h₀ : U i = T i := ite_eq_left hi
    have hAi : A i = fun _ => Ioc (a i) (b i) := funext fun _ => ite_eq_left hi
    have k₁ := thin_strip (hr i) h₁.1.1 h₁.2.1 (B w.1.1) (B w.1.2) (h₁.1.2 i) (h₁.2.2 i)
    have k₂ := thin_strip (hr i) h₂.1.1 h₂.2.1 (B w.2.1) (B w.2.2) (h₂.1.2 i) (h₂.2.2 i)
    let X₁ : Clock := ⟨f w.1,N w.1.1,N w.1.2,B w.1.1,B w.1.2,h₁.1.1,h₁.2.1,rfl⟩
    let X₂ : Clock := ⟨f w.2,N w.2.1,N w.2.2,B w.2.1,B w.2.2,h₂.1.1,h₂.2.1,rfl⟩
    have he := hs i (X₁,X₂) (⟨_,k₁.1⟩,⟨_,k₂.1⟩) fun k t u v z => by
      cases k
      exacts [k₂.2 t u v z,k₁.2 t u v z]
    rw [h₀]
    rw [← hT i] at he
    simp only [D₄,D₂,D,hAi]
    exact he
  have mW i : MeasurableSet (if p i then E i else ∅) := hU i ▸ mV (mU i)
  have hset (s : Finset (Fin m)) : (μ.prod μ) (⋂ i ∈ s,if p i then E i else ∅) =
      ((μ.prod μ).prod (μ.prod μ)) (⋂ i ∈ s,D₄ i ⁻¹' (G i ⁻¹' U i)) := by
    simp only [← hU]
    rw [← preimage_iInter₂,← Measure.map_apply mV (Finset.measurableSet_biInter s fun i _ => mU i),
      hlaw,Measure.map_apply (mf.prodMap mf) (Finset.measurableSet_biInter s fun i _ => mU i)]
    refine measure_congr ?_
    filter_upwards [hae] with w hw
    change Prod.map f f w ∈ ⋂ i ∈ s,U i ↔ w ∈ ⋂ i ∈ s,D₄ i ⁻¹' (G i ⁻¹' U i)
    simp only [mem_iInter]
    exact forall₂_congr fun i _ => hw i
  refine (iIndepSet_iff_meas_biInter mW).mpr fun s => ?_
  have hone (i : Fin m) := hset {i}
  simp only [Finset.mem_singleton,iInter_iInter_eq_left] at hone
  change (μ.prod μ) (⋂ i ∈ s,if p i then E i else ∅) =
    ∏ i ∈ s,(μ.prod μ) (if p i then E i else ∅)
  rw [hset s,iIndepFun_iff_measure_inter_preimage_eq_mul.mp iD₄ s fun i _ => mG i (mU i)]
  exact Finset.prod_congr rfl fun i _ => (hone i).symm

end TetrominoDeposition.Exchange.Radii
