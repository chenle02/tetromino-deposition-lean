/- Le Chen. T:sh-order, I14d, W1. The change in the eight strips from the prescribed
crossings D3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightChangesTarget
public import TetrominoDeposition.Exchange.MatchChanges
public import TetrominoDeposition.Exchange.MatchFilled
public import TetrominoDeposition.Mix.PathSumCount

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.Upright.Matching

open Shells Graphical
open Shells.Lines (Datum Allowed Change)
open Shells.Variables (Scales side time_mono)
open Exchange (Clock values)
open Exchange.Match
open Cell (AxisZ Copies Tag fillAt stored)

universe u

/-- The two clauses of a crossing read the launches of the closed strip only. -/
lemma succeeds_same {q : Crossing.Strip} {k : ℕ} {l : Fin k → Datum} {e σ H : ℝ}
    {U U' : Crossing.Points} {X Y : AxisZ}
    (h : ∀ t ∈ Icc q.a (q.a+q.d*q.r), ∀ z, Launch X t z ↔ Launch Y t z) (hU : U' ⊆ U)
    (K : q.succeeds l e σ H U X) : q.succeeds l e σ H U' Y := by
  constructor
  · intro i
    obtain ⟨p,hp,hr⟩ := K.1 i
    exact ⟨p,persist hp fun t h1 h2 e => h t ⟨time_mono h1,time_mono h2⟩ _,hr⟩
  · rintro p hp ⟨h1,h2⟩ ⟨u,hu,hu'⟩ hc
    refine K.2 p (persist (a := p.first) (b := p.last) ⟨hp,rfl,rfl⟩ fun t k1 k2 e => ?_).1
      ⟨h1,h2⟩ ⟨u,hU hu,hu'⟩ hc
    exact (h t ⟨time_mono (h1.trans k1),time_mono (k2.trans h2)⟩ _).symm

/-- The eight changes of the bar. The order of the choices is that of
Exchange.Match.eightChanges, and the hole is filled at the end. -/
theorem eightChanges {read : Insertion.Reader} {S : Scales} {g : ℝ → ℝ} {v : ℝ}
    (hS : S.Physical g)
    (hP : ∀ d D δ H e η : ℝ, Crossing.Parameters d D δ H e η →
      Crossing.Prescribed.{u} read S v d D δ H e η) : EightChanges.{u} S v := by
  intro Dc D δ Hc e η hDc hD ⟨hδ,hδ1⟩ hHc ⟨he,heδ⟩ ⟨hη,hη1⟩
  have hP' (i : Fin 4) : Crossing.Prescribed.{u} read S v (stripSpan i) Dc δ Hc e (η/8) :=
    hP _ _ _ _ _ _ ⟨span_cases i,hDc,⟨hδ,hδ1⟩,hHc,⟨he,heδ⟩,by constructor <;> linarith⟩
  choose C r₁ hC ht hr₁ using hP'
  have hC0 (i : Fin 4) : 0 < C i := one_pos.trans_le (hC i)
  have hq : 0 < ∏ i, 1/C i := Finset.prod_pos fun i _ => one_div_pos.2 (hC0 i)
  have hM : 0 < ∏ i, C i := Finset.prod_pos fun i _ => hC0 i
  have hq1 : ∏ i, 1/C i ≤ 1 := Finset.prod_le_one₀ (fun i _ => (one_div_pos.2 (hC0 i)).le)
    fun i _ => (div_le_one (hC0 i)).2 (hC i)
  have h1C : 1 ≤ ∏ i, C i := by
    rw [Fin.prod_univ_four]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (hC 0) (hC 1)) (hC 2)) (hC 3)
  refine ⟨(∏ i, 1/C i)*∏ i, 1/C i,(∏ i, C i)*∏ i, C i,Finset.univ.sup' ⟨0,Finset.mem_univ _⟩ r₁,
    ⟨mul_pos hq hq,(mul_le_mul hq1 hq1 hq.le zero_le_one).trans (mul_one 1).le⟩,mul_pos hM hM,(ht 0).trans (Finset.le_sup' r₁ (Finset.mem_univ 0)),?_⟩
  intro r hr
  have hri (i : Fin 4) : r₁ i ≤ r := (Finset.le_sup' r₁ (Finset.mem_univ i)).trans hr
  have hr0 : 0 < r := by linarith [hS.t₀_ge,ht 0,hri 0]
  have hW : 0 < S.W r := pow_pos (hS.pos r hr0) 2
  have hxD : (Dc+1)*S.W r ≤ D*S.W r := by gcongr; linarith
  have hs := fun i => hr₁ i r (hri i)
  choose σ hσ hσC hs using hs
  have hCle (i : Fin 4) : C i ≤ ∏ j, C j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact le_mul_of_one_le_right (hC0 i).le
      (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
        fun j _ => hC j)
  refine ⟨σ,fun i => ⟨hσ i,(hσC i).trans ((hCle i).trans (le_mul_of_one_le_left hM.le h1C))⟩,?_⟩
  intro Ω _ P _ N hN
  have h : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hN
  let Q := P.map (stored N fun _ => full)
  have hm := Cell.stored_meas h
  have hμ : Q.prod Q = (P.prod P).map
      (Prod.map (stored N fun _ => full) (stored N fun _ => full)) := Measure.map_prod_map P P hm hm
  have hs' := fun i => hs i Ω P N hN
  dsimp only at hs'
  choose V mV ρ pρ draw _ hd using hs'
  have hd' := fun i => hd i (stripStart r i) 0
  unfold Crossing.Strip.kernel at hd'
  simp only [Crossing.Strip.core, Int.cast_zero] at hd'
  choose c hc htrue hΘ using hd'
  let pts := fun i => (Crossing.Strip.mk S v r (stripSpan i) Dc (stripStart r i) 0).points read
    (draw i)
  have hc' (i : Fin 4) : Change (slab r ((Dc+1)*S.W r) i) (pts i) (c i) := hc i
  refine ⟨Quad V × Quad V,inferInstance,(quad ρ).prod (quad ρ),inferInstance,twos pts,two c,
    two_adds hc' hr0 (by gcongr; linarith),?_,?_⟩
  · intro X a k q hq
    refine ⟨?_,twos_inner hc' X a k q hq⟩
    obtain ⟨i,hi⟩ := hq
    exact htrue i _ _ q hi.1
  intro θ _ hθ
  have hθ' := hθ.trans hμ
  have pΘ (i : Fin 4) (l : Bool) : IsProbabilityMeasure ((θ.prod θ).map (fam S r D i l)) :=
    (Measure.isProbabilityMeasure_map_iff (fam_meas hr0 i l).aemeasurable).2 inferInstance
  have hT := fun i l => hΘ i Bool (by simp) ((θ.prod θ).map (fam S r D i l))
    (by rw [hμ]; exact fam_coupled h hθ' hr0 hxD i l)
  choose hadd _ G hG hGη hGi hA using hT
  have hA' := fun i l => (hA i l).2 (stripLines i) (lines_cases i)
  choose A hAm hAs hAe using hA'
  constructor
  · have hk : Measurable fun (X : Clock) (_ : Bool) => X :=
      Measurable.of_eval fun _ => measurable_id
    have one (i : Fin 4) : (θ.prod (ρ i)).map (uncurry (c i)) ≤ ENNReal.ofReal (C i) • θ := by
      have pk : IsProbabilityMeasure (θ.map fun X (_ : Bool) => X) :=
        (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).2 inferInstance
      have hc' := constant_coupled h hθ' (q := (stripStart r i,0))
        (c := box (stripStart r i) (stripStart r i+stripSpan i*r) ((Dc+1)*S.W r))
        (sub_pos.2 (strip_lt hr0 i))
      rw [box_strip,← hμ] at hc'
      exact density_one (hc i).meas (hΘ i Bool (by simp) _ hc').2.1
    have hp := pair_density (run_meas fun i => (hc i).meas)
      (run_density (fun i => (hc i).meas) one)
      (ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top)
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (hC0 i).le,← ENNReal.ofReal_mul hM.le] at hp
    exact hp
  let E : Fin 4 × Bool → Set (Clock × Clock) :=
    fun j => {X | fam S r D j.1 j.2 (trim r hr0 X) ∈ G j.1 j.2}
  have hE (j) : MeasurableSet (E j) :=
    ((fam_meas hr0 j.1 j.2).comp (trim_meas hr0)) (hG j.1 j.2)
  have cal : ∀ᵐ X ∂θ.prod θ, Calm S r D X := calm_ae h hθ'
  have back {X : Clock × Clock} (hX : Calm S r D X) (i : Fin 4) (l : Bool) :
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
    change 1 - η ≤ (θ.prod θ).real (⋂ j, E j)
    linarith
  · simp only [mem_iInter,E,mem_ofPred_eq,trim_same hr0 hXY]
  have aC (i : Fin 4) (l : Bool) := ae_of_ae_map (fam_meas hr0 i l).aemeasurable
    (Measure.ae_ae_of_ae_prod (hadd i l))
  filter_upwards [cal,ae_all_iff.2 fun i => ae_all_iff.2 (aC i)] with X hX gC hXE l hl
  let bad (i : Fin 4) (m : Bool) : Set (V i) := {y | ¬ ∀ k, Lines.Adds
    (pts i (fam S r D i m X k) y) (fam S r D i m X k) (c i (fam S r D i m X k) y)}
  let K (i : Fin 4) (m : Bool) : Set (V i) :=
    {y | (fam S r D i m X,l i m,y) ∈ A i m} \ toMeasurable (ρ i) (bad i m)
  have hKm (i : Fin 4) (m : Bool) : MeasurableSet (K i m) :=
    ((measurable_const.prodMk (measurable_const.prodMk measurable_id)) (hAm i m)).diff
      (measurableSet_toMeasurable _ _)
  have hK (m : Bool) (i : Fin 4) : ENNReal.ofReal (1/C i) ≤ ρ i (K i m) := by
    have h0 : ρ i (toMeasurable (ρ i) (bad i m)) = 0 :=
      (measure_toMeasurable _).trans (ae_iff.1 ((gC i m).mono fun _ hy k => (hy k).2))
    rw [measure_sdiff_null h0,ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact hAe i m _ ((back hX i m).1 (mem_iInter.1 hXE (i,m))) _ (hl i m)
  have hQm (m : Bool) : MeasurableSet {y : Quad V | ∀ i, Exchange.Match.pick i y ∈ K i m} := by
    have e1 : {y : Quad V | ∀ i, Exchange.Match.pick i y ∈ K i m} = ⋂ i, Exchange.Match.pick i ⁻¹' K i m := by
      ext y; simp
    rw [e1]
    exact .iInter fun i => (pick_law (ρ := ρ) i).measurable (hKm i m)
  refine ⟨{y | ∀ i, Exchange.Match.pick i y ∈ K i true} ×ˢ {y | ∀ i, Exchange.Match.pick i y ∈ K i false},
    (hQm true).prod (hQm false),?_,?_⟩
  · rw [Measure.prod_prod,ENNReal.ofReal_mul hq.le,
      ENNReal.ofReal_prod_of_nonneg fun i _ => (one_div_pos.2 (hC0 i)).le]
    exact mul_le_mul' (quad_success (hK true)) (quad_success (hK false))
  rintro a ⟨a1,a2⟩ w ⟨hw,hw1⟩ f b hf k k' i
  have hh (m : Bool) (i : Fin 4) : Exchange.Match.pick i (copyPart m a) ∈ K i m := by
    cases m
    exacts [a2 i,a1 i]
  have hi := hh (owner i k k') i
  have nb := by_contra fun g => hi.2 (subset_toMeasurable _ (bad i (owner i k k')) g)
  have st := fun {t} ht z => strip_two hc' hr0 hxD hX a i k k' (fun m => (nb m).1) (t := t) ht z
  have reg (Y : Clock × Clock) (m : Bool) : RegularAxis (side m (values Y)) := by
    cases m
    exacts [Y.2.2,Y.1.2]
  have fl {t : ℝ} (ht : t ∈ Icc (stripStart r i) (stripStart r i+stripSpan i*r)) (z : Tag) :=
    filled_launch (S := S) (D := D) (mul_nonneg hw.le hr0.le)
      (fun m => counted (reg (two c X a) m)) (counted_filled (reg (two c X a)) hf) k k' (t := t)
      (by nlinarith [strip_far hr0 i ht.1 ht.2]) z
  exact succeeds_same (q := strip S v r Dc i) (fun t ht z => (st ht z).2.trans (fl ht z).symm)
    (fun q hq => (st (Ioo_subset_Icc_self hq.2) q.2).1.1 hq.1) (hAs i (owner i k k') _ hi.1 k).2

end TetrominoDeposition.Sh.Upright.Matching
