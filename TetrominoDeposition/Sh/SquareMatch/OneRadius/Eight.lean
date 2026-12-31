/- Le Chen. The simultaneous choice of the eight changes from D3. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Strip
public import TetrominoDeposition.Sh.SquareMatch.Assembly.Lift
public import TetrominoDeposition.Sh.Swap.Density

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Graphical Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Shells.Lines (Change)
open Cell (stored)

/-- The strip data are chosen before either list or pair of offers. -/
def Eight (M₀ : Swap.Space) (S : Scales) (v : ℝ) : Prop :=
  ∀ Dc D δ Hc e η : ℝ, 2 ≤ Dc → Dc+2 < D → 0 < δ → δ < 1 → Dc+1 < Hc → 0 < e → e < δ/20 →
    0 < η → η < 1 →
  ∃ q M r₀ : ℝ, 0 < q ∧ 0 < M ∧ S.t₀ ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
  ∃ σ : Fin 4 → ℝ, (∀ i, 10*Hc ≤ σ i) ∧
  ∃ (A : Type) (_ : MeasurableSpace A) (ρ : Measure A) (_ : IsProbabilityMeasure ρ)
    (pts : Clock × Clock → A → Bool → Set (ℝ × Tag))
    (c : Clock × Clock → A → Clock × Clock), Match.Adds S r D pts c ∧
  (∀ X a k q, q ∈ pts X a k → q.2.2 = true) ∧
  (∀ X a k, ∀ q ∈ pts X a k, ∃ i,
    q.1 ∈ Ioo (stripStart r i) (stripStart r i+stripSpan i*r)) ∧

    ((M₀.fresh).prod ρ).map (uncurry c) ≤ ENNReal.ofReal M • M₀.fresh ∧
    ∃ G : Set (Clock × Clock), MeasurableSet G ∧ 1-η ≤ (M₀.fresh).real G ∧
      (∀ X Y, Match.SameStrips r X Y → (X ∈ G ↔ Y ∈ G)) ∧
      ∀ᵐ X ∂M₀.fresh, X ∈ G →
        ∀ l : ∀ i : Fin 4, Bool → Fin (stripLines i) → Datum,
          (∀ i k, Allowed Dc δ (stripSpan i) (l i k)) →
        ∃ H : Set A, MeasurableSet H ∧ ENNReal.ofReal q ≤ ρ H ∧
          ∀ a ∈ H, ∀ (k k' : Bool) (i : Fin 4),
            let X' := assigned S r D (values (c X a)) k k'
            (∀ j, Follows S v (stripStart r i) r (stripSpan i) e (σ i)
              (l i (owner i k k') j) X') ∧
            Single S v (stripStart r i) r (stripSpan i) e (σ i) Hc (l i (owner i k k'))
              {z ∈ seen S r D (pts X a) k k' |
                z.1 ∈ Ioo (stripStart r i) (stripStart r i+stripSpan i*r)} X'

open Exchange.Match

/-- Adapt the finite product in Exchange.MatchChanges. All points in the
eight sets have true marks, including on the discarded samples. -/
theorem eight (hD3 : AnchorCrossings.{u}) {g : ℝ → ℝ} {S : Scales} {M₀ : Swap.Space}
    (hg : Cuts.Speed.{u} g) (hS : S.Physical g) (law : M₀.Law) : Eight M₀ S (g 0) := by
  intro Dc D δ Hc e η hDc hD hδ hδ1 hHc he heδ hη hη1
  have := law.1
  have := Build.high_prob.{u} law
  let P := Build.high.{u} M₀
  let N := Build.countHigh.{u}
  let B := fun _ : Build.Higher.{u} => full
  have h : MarkedClocks 1 P N B := Mix.plain_clocks (Build.clocks law)
  let Q := P.map (stored N B)
  have hQ : Q = M₀.μ.map (stored Swap.counts (fun _ => full)) := by
    exact Measure.map_map (Cell.stored_meas h) measurable_up
  have hm := Cell.stored_meas h
  have hμ : Q.prod Q = (P.prod P).map (Prod.map (stored N B) (stored N B)) :=
    Measure.map_prod_map P P hm hm
  have hP' (i : Fin 4) : Crossing.Prescribed (Q.prod Q) S (g 0) (stripSpan i) Dc δ Hc e (η/8) :=
    (hD3 g S hg hS _ P N (Build.clocks law)
    (stripSpan i) Dc δ Hc e (η/8)
    ⟨span_cases i,hDc,⟨hδ,hδ1⟩,hHc,⟨he,heδ⟩,by constructor <;> linarith⟩).2
  choose C r₁ hC ht hr₁ using hP'
  have hC0 (i : Fin 4) : 0 < C i := one_pos.trans_le (hC i)
  have hq : 0 < ∏ i, 1/C i := Finset.prod_pos fun i _ => one_div_pos.2 (hC0 i)
  have hM : 0 < ∏ i, C i := Finset.prod_pos fun i _ => hC0 i
  refine ⟨(∏ i, 1/C i)*∏ i, 1/C i,(∏ i, C i)*∏ i, C i,Finset.univ.sup' ⟨0,Finset.mem_univ _⟩ r₁,
    mul_pos hq hq,mul_pos hM hM,(ht 0).trans (Finset.le_sup' r₁ (Finset.mem_univ 0)),?_⟩
  intro r hr
  have hri (i : Fin 4) : r₁ i ≤ r := (Finset.le_sup' r₁ (Finset.mem_univ i)).trans hr
  have hr0 : 0 < r := by linarith [hS.t₀_ge,ht 0,hri 0]
  have hW : 0 < S.W r := pow_pos (hS.pos r hr0) 2
  have hxD : (Dc+1)*S.W r ≤ D*S.W r := by gcongr; linarith
  have hs := fun i => hr₁ i r (hri i)
  choose σ hσ hσC hs using hs
  have hs' := fun i => hs i (stripStart r i) 0
  unfold Crossing.Strip.kernel at hs'
  simp only [Crossing.Strip.core, Int.cast_zero] at hs'
  choose V mV ρ pρ pts c hc htrue hΘ using hs'
  have hc' (i : Fin 4) : Change (slab r ((Dc+1)*S.W r) i) (pts i) (c i) := hc i
  refine ⟨σ,hσ,Quad V × Quad V,inferInstance,(quad ρ).prod (quad ρ),inferInstance,twos pts,two c,
    two_adds hc' hr0 (by gcongr; linarith),?_,twos_inner hc',?_⟩
  · rintro X a k q ⟨i,hi⟩
    exact htrue i _ _ q hi.1
  let θ := M₀.μ
  have hθ : θ.map Subtype.val = Q.prod Q := by
    rw [hQ]
    exact law.2.2.1
  have hθ' := hθ.trans hμ
  have pΘ (i : Fin 4) (l : Bool) : IsProbabilityMeasure ((θ.prod θ).map (fam S r D i l)) :=
    (Measure.isProbabilityMeasure_map_iff (fam_meas hr0 i l).aemeasurable).2 inferInstance
  have hT := fun i l => hΘ i Bool (by simp) ((θ.prod θ).map (fam S r D i l))
    (by rw [hμ]; exact fam_coupled h hθ' hr0 hxD i l)
  choose hadd _ G hG hGη hGi hA using hT
  have hA' := fun i l => hA i l (stripLines i) (lines_cases i)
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
      (measure_toMeasurable _).trans (ae_iff.1 (gC i m))
    rw [measure_sdiff_null h0,ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact hAe i m _ ((back hX i m).1 (mem_iInter.1 hXE (i,m))) _ (hl i m)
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
  have dpos : stripSpan i ≠ 0 := by rcases span_cases i with hh|hh <;> rw [hh] <;> norm_num
  obtain ⟨f1,f2⟩ := as_lines dpos (hAs i (owner i k k') _ hi.1 k).2
  have nb := by_contra fun g => hi.2 (subset_toMeasurable _ (bad i (owner i k k')) g)
  have st := fun {t} ht z => strip_two hc' hr0 hxD hX a i k k' (fun m => (nb m).1) (t := t) ht z
  exact ⟨fun j => Join.follows_same (fun t ht z => (st ht z).2) (f1 j),
    Join.single_same (fun t ht z => (st ht z).2)
      (fun q hq => (st (Ioo_subset_Icc_self hq.2) q.2).1.1 hq.1) f2⟩

end TetrominoDeposition.Sh.SquareMatch.Join
