/-
Le Chen. A part of the proof: `Exchange/MatchChanges` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchChanges
public import TetrominoDeposition.Mix.CutMatchChangesTarget
public import TetrominoDeposition.Exchange.MatchChangesTarget
public import TetrominoDeposition.Mix.CutMatchEight
public import TetrominoDeposition.Exchange.MatchEight
public import TetrominoDeposition.Mix.CutMatchTrim
public import TetrominoDeposition.Exchange.MatchTrim

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Shells Shells.Variables Shells.Lines
open Cell (AxisZ Tag Copies stored)
open Graphical (Counts)
open Diameter (Region)

variable {S : Spans} {r D x : ℝ}

section Pair

variable {V : Fin 4 → Type} [∀ i, MeasurableSpace (V i)]

variable {pts : ∀ i, Exchange.Clock → V i → Set (ℝ × Tag)}
  {c : ∀ i, Exchange.Clock → V i → Exchange.Clock}

variable (H : ∀ i, Change (slab r x i) (pts i) (c i))
include H

theorem two_adds (hr : 0 < r) (hx : x < (D-1)*S.W r) : Adds S r D (twos pts) (two c) where
  meas := by
    have h := run_meas fun i => (H i).meas
    exact (h.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      (h.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  reads := by
    intro X Y h a
    funext k
    refine Set.ext fun q => exists_congr fun i => ?_
    have ag (t : ℝ) (ht : t ∈ Icc (stripStart r i) (stripStart r i+stripSpan i*r)) (z : Tag) :
        Launch (side k X).1 t z ↔ Launch (side k Y).1 t z := by
      have := (strip_times hr ht).1
      exact h k t this.1 this.2 z
    have e : pts i (side k X) (Match.pick i (copyPart k a)) =
        pts i (side k Y) (Match.pick i (copyPart k a)) :=
      (H i).reads _ _ (fun t ht z _ => ag t ht z) _
    unfold gate
    rw [e]
    refine and_congr_right fun _ => forall₂_congr fun p hp => forall_congr' fun z => not_congr ?_
    exact ag _ (Ioo_subset_Icc_self (((H i).inside _ _).2 p hp).1) z
  inside := by
    intro X a k
    constructor
    · refine (Set.finite_iUnion fun i => ((H i).inside (side k X) (Match.pick i (copyPart k
      a))).1).subset ?_
      rintro q ⟨i,hq⟩
      exact mem_iUnion.2 ⟨i,hq.1⟩
    · rintro q ⟨i,hq⟩
      obtain ⟨h1,h2⟩ := ((H i).inside _ _).2 q hq.1
      obtain ⟨h3,h4,-⟩ := strip_inner hr i h1
      refine ⟨h3,h4,lt_of_le_of_lt ?_ hx⟩
      have : |(q.2.1:ℝ)-0| ≤ x := h2
      rwa [sub_zero] at this
  adds := fun X a k t z => two_launch H hr X a k t z

/-- An assignment of the changed pair. -/
lemma assigned_two (hr : 0 < r) (X : Exchange.Clock × Exchange.Clock)
    (a : Quad V × Quad V) (k k' : Bool) (t : ℝ)
    (z : Tag) : Launch (assigned S r D (values (two c X a)) k k') t z ↔
      Launch (assigned S r D (values X) k k') t z ∨ (t,z) ∈ seen S r D (twos pts X a) k k' := by
  have hc (X : Exchange.Clock × Exchange.Clock) (k : Bool) : Counted (side k (values X)) := by
    cases k
    exacts [counted X.2.2,counted X.1.2]
  have hs (X : Exchange.Clock × Exchange.Clock) (k : Bool) : side k (values X) = (side k X).1 := by
    cases k <;> rfl
  rw [assigned_launch (hc _),assigned_launch (hc _)]
  simp only [hs,seen,mem_ofPred_eq]
  split_ifs
  exacts [two_launch H hr X a k' t z,two_launch H hr X a k t z]

/-- In a closed strip an assignment sees the points of that strip for its owner. -/
lemma seen_strip (hr : 0 < r) (hx : x ≤ D*S.W r) (X : Exchange.Clock × Exchange.Clock)
    (a : Quad V × Quad V)
    (i : Fin 4) (k k' : Bool) {t : ℝ}
    (ht : t ∈ Icc (stripStart r i) (stripStart r i+stripSpan i*r)) (z : Tag) :
    let l := owner i k k'
    (t,z) ∈ seen S r D (twos pts X a) k k' ↔
      (t,z) ∈ gate (side l X).1 (pts i (side l X) (Match.pick i (copyPart l a))) := by
  intro l
  have one (m : Bool) : (t,z) ∈ twos pts X a m ↔
      (t,z) ∈ gate (side m X).1 (pts i (side m X) (Match.pick i (copyPart m a))) := by
    refine ⟨?_,fun h => ⟨i,h⟩⟩
    rintro ⟨j,hj⟩
    by_cases hij : j = i
    · subst hij; exact hj
    · exact absurd ht (strip_apart (x := x) hr j i hij t (((H j).inside _ _).2 _ hj.1).1)
  have off (m : Bool)
      (h : (t,z) ∈ gate (side m X).1 (pts i (side m X) (Match.pick i (copyPart m a)))) :
      |t| ≠ r ∧ |(z.1:ℝ)| ≤ D*S.W r := by
    obtain ⟨h1,h2⟩ := ((H i).inside _ _).2 _ h.1
    have h3 : |(z.1:ℝ)-0| ≤ x := h2
    rw [sub_zero] at h3
    exact ⟨(strip_inner hr i h1).2.2,h3.trans hx⟩
  obtain ⟨h0,h1,h2⟩ := strip_times hr ht
  simp only [seen,mem_ofPred_eq,hole_iff hr (by linarith [h0.1] : 0 < |t|)]
  by_cases ho : Match.Outer i
  · have e : l = k := ite_eq_left (show i = 0 ∨ i = 3 from ho)
    rw [e]
    split_ifs with hh
    · have hr' := le_antisymm hh.1 (h1 ho)
      rw [one]
      exact iff_of_false (fun h => (off _ h).1 hr') fun h => (off _ h).1 hr'
    · exact one k
  · have e : l = k' := ite_eq_right (show ¬ (i = 0 ∨ i = 3) from ho)
    rw [e]
    split_ifs with hh
    · exact one k'
    · rw [one]
      exact iff_of_false (fun h => hh ⟨h2 ho,(off _ h).2⟩) fun h => hh ⟨h2 ho,(off _ h).2⟩

/-- In a closed strip, without clashes, the assignment of the changed pair is the changed
family of the strip, and the points seen there are those of the family. -/
theorem strip_two (hr : 0 < r) (hx : x ≤ D*S.W r) {X : Exchange.Clock × Exchange.Clock}
    (hX : Calm S r D X)
    (a : Quad V × Quad V) (i : Fin 4) (k k' : Bool)
    (hq : ∀ m, ∀ p ∈ pts i (fam S r D i (owner i k k') X m)
      (Match.pick i (copyPart (owner i k k') a)),
      ∀ z, ¬ Launch (fam S r D i (owner i k k') X m).1 p.1 z)
    {t : ℝ} (ht : t ∈ Icc (stripStart r i) (stripStart r i+stripSpan i*r)) (z : Tag) :
    let Z := fam S r D i (owner i k k') X k
    let y := Match.pick i (copyPart (owner i k k') a)
    ((t,z) ∈ seen S r D (twos pts X a) k k' ↔ (t,z) ∈ pts i Z y) ∧
    (Launch (c i Z y).1 t z ↔ Launch (assigned S r D (values (two c X a)) k k') t z) := by
  intro Z y
  have es (m : Bool) : pts i (fam S r D i (owner i k k') X m) y =
      pts i (side (owner i k k') X) y := (H i).reads _ _ (fam_agree hr hX hx i _ m) y
  have el : fam S r D i (owner i k k') X (owner i k k') = side (owner i k k') X := by
    simp [fam,glued]
  have h1 : (t,z) ∈ seen S r D (twos pts X a) k k' ↔ (t,z) ∈ pts i Z y := by
    refine (seen_strip H hr hx X a i k k' ht z).trans ?_
    rw [es k]
    refine ⟨fun h => h.1,fun h => ⟨h,fun p hp w => ?_⟩⟩
    have := hq (owner i k k') p (by rw [es]; exact hp) w
    rwa [el] at this
  refine ⟨h1,?_⟩
  rw [((H i).adds Z y (hq k)).2,assigned_two H hr,h1,fam_launch hr hX i k k' ht z]

end Pair

/-- The change, the event and the successes for all lines, from the prescribed lines of the four
strips at this radius. -/
theorem eightChanges {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval} (h : MarkedClocks α P N B)
    {v Dc δ Hc e η : ℝ} {C : Fin 4 → ℝ} (hr0 : 0 < r) (hW : 0 < S.W r) (_hDc : 2 ≤ Dc)
    (hD : Dc+2 < D) (hC : ∀ i, 1 ≤ C i)
    (hs : ∀ i, LinesAt ((P.prod P).map (Prod.map (stored N B) (stored N B))) v r (S.W r) (S.B r)
      (stripSpan i) Dc δ Hc e (η/8) (C i)) :
    EightChanges ((P.prod P).map (Prod.map (stored N B) (stored N B))) v S r Dc D δ Hc e η
      ((∏ i, 1/C i)*∏ i, 1/C i) ((∏ i, C i)*∏ i, C i) := by
  have hC0 (i : Fin 4) : 0 < C i := one_pos.trans_le (hC i)
  have hq : 0 < ∏ i, 1/C i := Finset.prod_pos fun i _ => one_div_pos.2 (hC0 i)
  have hM : 0 < ∏ i, C i := Finset.prod_pos fun i _ => hC0 i
  have hxD : (Dc+1)*S.W r ≤ D*S.W r := by gcongr; linarith
  choose σ hσ hσC hs using hs
  have hs' := fun i => hs i (stripStart r i)
  dsimp only at hs'
  choose V mV ρ pρ pts c hc hΘ using hs'
  refine ⟨σ,hσ,Quad V × Quad V,inferInstance,(quad ρ).prod (quad ρ),inferInstance,twos pts,two c,
    two_adds hc hr0 (by gcongr; linarith),twos_inner hc,?_⟩
  intro θ _ hθ
  have pΘ (i : Fin 4) (l : Bool) : IsProbabilityMeasure ((θ.prod θ).map (fam S r D i l)) :=
    (Measure.isProbabilityMeasure_map_iff (fam_meas hr0 i l).aemeasurable).2 inferInstance
  have hT := fun i l => hΘ i Bool (by simp) ((θ.prod θ).map (fam S r D i l))
    (fam_coupled h hθ hr0 hxD i l)
  choose hadd _ G hG hGη hGi hA using hT
  have hA' := fun i l => hA i l (stripLines i) (lines_cases i)
  choose A hAm hAs hAe using hA'
  constructor
  · have hk : Measurable fun (X : Exchange.Clock) (_ : Bool) => X :=
      Measurable.of_eval fun _ => measurable_id
    have one (i : Fin 4) : (θ.prod (ρ i)).map (uncurry (c i)) ≤ ENNReal.ofReal (C i) • θ := by
      have pk : IsProbabilityMeasure (θ.map fun X (_ : Bool) => X) :=
        (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).2 inferInstance
      have hc' := constant_coupled h hθ (q := (stripStart r i,0))
        (c := box (stripStart r i) (stripStart r i+stripSpan i*r) ((Dc+1)*S.W r))
        (sub_pos.2 (strip_lt hr0 i))
      rw [box_strip] at hc'
      exact density_one (hc i).meas (hΘ i Bool (by simp) _ hc').2.1
    have hp := pair_density (run_meas fun i => (hc i).meas)
      (run_density (fun i => (hc i).meas) one)
      (ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top)
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (hC0 i).le,← ENNReal.ofReal_mul hM.le] at hp
    exact hp
  let E : Fin 4 × Bool → Set (Exchange.Clock × Exchange.Clock) :=
    fun j => {X | fam S r D j.1 j.2 (trim r hr0 X) ∈ G j.1 j.2}
  have hE (j) : MeasurableSet (E j) :=
    ((fam_meas hr0 j.1 j.2).comp (trim_meas hr0)) (hG j.1 j.2)
  have cal : ∀ᵐ X ∂θ.prod θ, Calm S r D X := calm_ae h hθ
  have back {X : Exchange.Clock × Exchange.Clock} (hX : Calm S r D X) (i : Fin 4) (l : Bool) :
      X ∈ E (i,l) ↔ fam S r D i l X ∈ G i l := hGi i l _ _ fun k => trim_agree hr0 hX i l k
  refine ⟨⋂ j, E j,.iInter hE,?_,fun X Y hXY => ?_,?_⟩
  · have hl (j : Fin 4 × Bool) : 1-η/8 ≤ (θ.prod θ).real (E j) := by
      have e1 : E j =ᵐ[θ.prod θ] fam S r D j.1 j.2 ⁻¹' G j.1 j.2 := by
        filter_upwards [cal] with X hX
        exact back hX j.1 j.2
      rw [measureReal_congr e1,← map_measureReal_apply (fam_meas hr0 j.1 j.2) (hG j.1 j.2)]
      exact hGη j.1 j.2
    have := all_likely hE hl
    have e8 : (Fintype.card (Fin 4 × Bool) : ℝ) = 8 := by norm_num
    rw [e8] at this
    linarith
  · simp only [mem_iInter,E,mem_ofPred_eq,trim_same hr0 hXY]
  have aA (i : Fin 4) (l : Bool) := ae_of_ae_map (fam_meas hr0 i l).aemeasurable (hAe i l)
  have aC (i : Fin 4) (l : Bool) := ae_of_ae_map (fam_meas hr0 i l).aemeasurable
    (Measure.ae_ae_of_ae_prod (hadd i l))
  filter_upwards [cal,ae_all_iff.2 fun i => ae_all_iff.2 (aA i),
    ae_all_iff.2 fun i => ae_all_iff.2 (aC i)] with X hX gA gC hXE l hl
  let bad (i : Fin 4) (m : Bool) : Set (V i) := {y | ¬ ∀ k, Lines.Adds
    (pts i (fam S r D i m X k) y) (fam S r D i m X k) (c i (fam S r D i m X k) y)}
  let K (i : Fin 4) (m : Bool) : Set (V i) :=
    {y | (fam S r D i m X,l i m,y) ∈ A i m} \ toMeasurable (ρ i) (bad i m)
  have hKm (i : Fin 4) (m : Bool) : MeasurableSet (K i m) :=
    ((measurable_const.prodMk (measurable_const.prodMk measurable_id)) (hAm i m)).diff
      (measurableSet_toMeasurable _ _)
  have hK (m : Bool) (i : Fin 4) : ENNReal.ofReal (1/C i) ≤ ρ i (K i m) := by
    have h0 : ρ i (toMeasurable (ρ i) (bad i m)) = 0 :=
      (measure_toMeasurable _).trans (ae_iff.1 (gC i m))
    rw [measure_sdiff_null h0,ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact gA i m ((back hX i m).1 (mem_iInter.1 hXE (i,m))) _ (hl i m)
  have hQm (m : Bool) : MeasurableSet {y : Quad V | ∀ i, Match.pick i y ∈ K i m} := by
    have e1 : {y : Quad V | ∀ i, Match.pick i y ∈ K i m} = ⋂ i, Match.pick i ⁻¹' K i m := by
      ext y; simp
    rw [e1]
    exact .iInter fun i => (pick_law (ρ := ρ) i).measurable (hKm i m)
  refine ⟨{y | ∀ i, Match.pick i y ∈ K i true} ×ˢ {y | ∀ i, Match.pick i y ∈ K i false},
    (hQm true).prod (hQm false),?_,?_⟩
  · rw [Measure.prod_prod,ENNReal.ofReal_mul hq.le,
      ENNReal.ofReal_prod_of_nonneg fun i _ => (one_div_pos.2 (hC0 i)).le]
    exact mul_le_mul' (quad_success (hK true)) (quad_success (hK false))
  rintro a ⟨a1,a2⟩ k k' i
  have hh (m : Bool) (i : Fin 4) : Match.pick i (copyPart m a) ∈ K i m := by
    cases m
    exacts [a2 i,a1 i]
  have hi := hh (owner i k k') i
  obtain ⟨f1,f2⟩ := hAs i (owner i k k') _ hi.1 k
  have nb := by_contra fun g => hi.2 (subset_toMeasurable _ (bad i (owner i k k')) g)
  have st := fun {t} ht z => strip_two hc hr0 hxD hX a i k k' (fun m => (nb m).1) (t := t) ht z
  exact ⟨fun j => follows_same (fun t ht z => (st ht z).2) (f1 j),
    single_same (fun t ht z => (st ht z).2)
      (fun q hq => (st (Ioo_subset_Icc_self hq.2) q.2).1.1 hq.1) f2⟩

end TetrominoDeposition.Mix.CutMatching
