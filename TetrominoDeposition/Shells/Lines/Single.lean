/-
Le Chen. The changes of one box at a time, proved from the gain in a box. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Lines.SingleTarget
public import TetrominoDeposition.Shells.Lines.SingleAct
public import TetrominoDeposition.Shells.Lines.Request
public import TetrominoDeposition.Shells.Lines.Inputs
public import TetrominoDeposition.Shells.GainLinks
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Shells.ClockLaw.Closure
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter (Region)
open Interior (CostComparison)
open Insertion
open Common (ask QuietEnds)
open GainLinks (Links links_read links_increasing links_local)

/-- The return is a measurable event of its box, kept by every insertion. -/
theorem return_event (cut : ∀ X, RegularAxis X → Cutting X) (v u h w g : ℝ) (i : ℤ) :
    ∃ F : Set AxisZ, MeasurableSet F ∧
      (Region.mk u (u+h) (siteWindow i w)).Local (fun X => X ∈ F) ∧ Lasting F ∧
      ∀ X, RegularAxis X → (X ∈ F ↔ Return v u h w g i X) := by
  obtain ⟨F,hF⟩ := links_read u h v (-g) {i} {i} (siteWindow i w)
  have hl := links_local (D := Region.mk u (u+h) (siteWindow i w)) le_rfl le_rfl subset_rfl hF
  refine ⟨F,hF.1,hl,lasting_of_local hl (links_increasing cut hF),fun X hx => ?_⟩
  rw [hF.2 X hx]
  constructor
  · intro h
    obtain ⟨p,⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := h i rfl i rfl
    exact ⟨p,h₁,h₃,h₄,h₂,h₅⟩
  · rintro ⟨p,h₁,h₃,h₄,h₂,h₅⟩ _ rfl _ rfl
    exact ⟨p,⟨h₁,h₂⟩,h₃,h₄,h₅⟩

/-- No launch at a fixed time of the strip, as a local event. -/
theorem still_local {read : Reader} (he : Extraction read) {lo hi t : ℝ} (ht : t ∈ Icc lo hi) :
    (Region.mk lo hi univ).Local (fun X => X ∈ {X | Still read t X}) := by
  intro X Y hx hy h
  refine propext ((still_iff he hx).trans (Iff.trans ?_ (still_iff he hy).symm))
  exact forall_congr' fun z => not_congr (h t ht z trivial)

theorem single_changes.{u} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → AxisZ} {S : Scales} {v : ℝ → ℝ} {read : Reader}
    {k : Request → Rule} (cut : ∀ X, RegularAxis X → Cutting X) (hS : S.Physical v)
    (hl : Diameter.ClockLaw (P.map f)) (hG : Diameter.ConfinedGain (P.map f) S (v 0))
    (hf : Measurable f) (hq : ∀ a, ∀ᵐ ω ∂P, RegularAxis (f ω) ∧ ∀ z, ¬ Launch (f ω) a z)
    (he : Extraction read)
    (hM : ∀ b : Band, 0 < b.span → ∀ o : Origin,
      (P.map f).map (read b o) = localLaw (P.map f) read b)
    (hC : ∀ (I : Type) [Fintype I] (r : I → Request),
      (∀ i, Admissible (P.map f) read (r i)) → FiniteChanges.{u} P f (P.map f) read k r) :
    SingleChanges P f S v := by
  have hμ : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hp : MeasurePreserving f P (P.map f) := ⟨hf,rfl⟩
  intro Φ ε C κ hC₁ hcost
  obtain ⟨A,R,hA,hR,hlev⟩ := level_return cut hl hS hG
  refine ⟨A,R,hA,hR,fun H hH => ?_⟩
  filter_upwards [hlev (H true) (hH true),hlev (H false) (hH false),eventually_ge_atTop 1]
    with s h₁ h₀ hs
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hlev' (e : Bool) : ∀ (u : ℝ) (i : ℤ), ∃ F : Set AxisZ, MeasurableSet F ∧
      (Region.mk u (u+s/4) (siteWindow i (R*S.W s))).Local (fun X => X ∈ F) ∧
      Real.exp (-A*H e^2) ≤ (P.map f).real F ∧
      ∀ X, RegularAxis X → X ∈ F → Return (v 0) u (s/4) (R*S.W s) (H e*S.B s) i X := by
    cases e
    · exact h₀
    · exact h₁
  intro I _ b z c e lo hi hb
  let u (i : I) : ℝ := b i+3*s/8
  choose F hF hFl hFk hFr using fun i =>
    return_event cut (v 0) (u i) (s/4) (R*S.W s) (H (e i)*S.B s) (c i)
  let r (i : I) : Request := ask (u i) (s/4) (c i) (R*S.W s) (F i)
  let o (i : I) : Origin := (u i,0)
  have hs₄ : 0 < s/4 := by positivity
  have hquiet (i : I) : ∀ᵐ ω ∂P, RegularAxis (f ω) ∧ QuietEnds (u i) (s/4) (f ω) := by
    filter_upwards [hq (u i),hq (u i+s/4)] with ω k₁ k₂
    exact ⟨k₁.1,fun z => ⟨k₁.2 z,k₂.2 z⟩⟩
  have hmass (i : I) : ENNReal.ofReal (Real.exp (-A*H (e i)^2)) ≤ P.map f (F i) := by
    obtain ⟨F',hF',-,hpr,hret⟩ := hlev' (e i) (u i) (c i)
    refine (ENNReal.ofReal_le_of_le_toReal hpr).trans ?_
    rw [Measure.map_apply hf hF',Measure.map_apply hf (hF i)]
    refine measure_mono_ae ?_
    filter_upwards [hq 0] with ω hω h
    exact (hFr i _ hω.1).mpr (hret _ hω.1 h)
  have hpos (i : I) : 0 < P.map f (F i) :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le (hmass i)
  have hask (i : I) : mass (P.map f) read (r i) = P.map f (F i) :=
    ask_mass hf.aemeasurable he hs₄ (hF i) (hFl i) (hquiet i) (hM _ hs₄ _)
  have hadm (i : I) : Admissible (P.map f) read (r i) :=
    (hFk i).admissible hf.aemeasurable he hs₄ (hF i) (hFl i) (hquiet i) (hM _ hs₄ _) (hpos i)
  have hfin := hC I r hadm
  have hin (i : I) (t : ℝ) (y : ℤ) (h : Inside (r i).band (o i) t y) :
      t ∈ Ioo (u i) (u i+s/4) ∧ y ∈ siteWindow (c i) (R*S.W s) := by
    refine ⟨h.1,?_⟩
    have h₂ : y-0 ∈ ((Common.strip (s/4) (c i) (R*S.W s)).sites : Set ℤ) := h.2
    rwa [Common.strip_sites,sub_zero] at h₂
  have hinv (i : I) : (mass (P.map f) read (r i))⁻¹ ≤
      ENNReal.ofReal (Real.exp (A*H (e i)^2)) := by
    rw [hask i,show A*H (e i)^2 = -(-A*H (e i)^2) by ring,Real.exp_neg,
      ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
    exact ENNReal.inv_le_inv.mpr (hmass i)
  refine ⟨read,k,r,o,he,hfin,fun i => ⟨hs₄,hin i⟩,hinv,fun η U hη hU hUη => ?_⟩
  choose E hE hEl hEp hEc using fun i => hcost s hs (b i) (z i) (U (e i)) (hU _)
  let D (i : I) : Set AxisZ :=
    E i ∩ ({X | Still read (b i) X} ∩ {X | Still read (b i+s) X})
  have hD (i : I) : MeasurableSet (D i) :=
    (hE i).inter ((still_meas he _).inter (still_meas he _))
  have hsub (i : I) (t : ℝ) (y : ℤ) (h : Inside (r i).band (o i) t y) : t ∈ Ioo lo hi := by
    obtain ⟨⟨h₁,h₂⟩,-⟩ := hin i t y h
    obtain ⟨h₃,h₄⟩ := hb i
    change b i+3*s/8 < t at h₁
    change t < b i+3*s/8+s/4 at h₂
    exact ⟨by linarith,by linarith⟩
  have hsucc (i : I) : ∀ X, RegularAxis X →
      (∀ z, ¬ Launch X (o i).1 z ∧ ¬ Launch X ((o i).1+(r i).band.span) z) →
      X ∈ SuccessAt read (r i) (o i) → X ∈ F i := fun X hx hX h =>
    (ask_iff he hs₄ (hFl i) hx hX).mp h
  refine ⟨⋃ i, failed read k r o i (F i ∩ D i),
    MeasurableSet.iUnion fun i => failed_meas hfin.1 i ((hF i).inter (hD i)),?_,?_,?_⟩
  · intro X Y h x
    simp only [mem_iUnion]
    refine exists_congr fun i => failed_agree he (fun _ => hs₄) hsub h x i ?_
    obtain ⟨h₃,h₄⟩ := hb i
    have l₁ := local_mono (R := Region.mk lo hi univ) (hFl i)
      (show lo ≤ b i+3*s/8 by linarith) (show b i+3*s/8+s/4 ≤ hi by linarith) (subset_univ _)
    have l₂ := local_mono (R := Region.mk lo hi univ) (hEl i) h₃ h₄ subset_rfl
    have l₃ := still_local he (lo := lo) (hi := hi) (t := b i) ⟨h₃,by linarith⟩
    have l₄ := still_local he (lo := lo) (hi := hi) (t := b i+s) ⟨by linarith,h₄⟩
    intro X Y hx hy h
    exact congrArg₂ And (l₁ X Y hx hy h) (congrArg₂ And (l₂ X Y hx hy h)
      (congrArg₂ And (l₃ X Y hx hy h) (l₄ X Y hx hy h)))
  · intro θ hθ
    refine ENNReal.toReal_le_of_le_ofReal hη.le ((measure_iUnion_fintype_le _ _).trans ?_)
    have hone (i : I) : (θ.prod (uniforms I)) (failed read k r o i (F i ∩ D i)) ≤
        ENNReal.ofReal (η/Fintype.card I) := by
      refine (failed_prob hfin hp hθ i (hF i) (hD i) (hsucc i)).trans ?_
      have hn : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
      have hP : P {ω | f ω ∉ D i} ≤ ENNReal.ofReal (C*Real.exp (-U (e i))) := by
        refine le_trans (measure_mono_ae ?_) (ENNReal.le_ofReal_iff_toReal_le (by finiteness)
          (by positivity) |>.mpr (hEp i))
        filter_upwards [hq (b i),hq (b i+s)] with ω k₁ k₂ h h'
        exact h ⟨h',(still_iff he k₁.1).mpr k₁.2,(still_iff he k₁.1).mpr k₂.2⟩
      refine (mul_le_mul' (hinv i) hP).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hh := parameter (C := C) (zero_lt_one.trans_le hC₁) hη (Fintype.card I)
        (u := U (e i)-A*H (e i)^2) (by linarith [hUη (e i)])
      rw [le_div_iff₀ hn]
      calc _ = Fintype.card I*(C*(Real.exp (A*H (e i)^2)*Real.exp (-U (e i)))) := by ring
        _ = Fintype.card I*(C*Real.exp (-(U (e i)-A*H (e i)^2))) := by
            rw [← Real.exp_add]; congr 3; ring
        _ ≤ η := hh
    refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rcases (Fintype.card I).eq_zero_or_pos with h | h
    · simp [h]
    · have hn : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr h
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hn.le,mul_div_cancel₀ _ hn.ne']
  · intro X x h i
    simp only [mem_iUnion,not_exists] at h
    have ha : Applies read k r o {i} X.1 x := by
      by_contra hn
      exact h i (.inl hn)
    have hd : (act read k r o X (x,{i})).1 ∈ F i ∩ D i := by
      by_contra hn
      exact h i (.inr hn)
    have hx := (act read k r o X (x,{i})).2
    obtain ⟨hd₁,hd₂,hd₃,hd₄⟩ := hd
    exact ⟨ha,(hFr i _ hx).mp hd₁,hEc i _ hx
      (fun z => ⟨(still_iff he hx).mp hd₃ z,(still_iff he hx).mp hd₄ z⟩) hd₂⟩

/-- The single changes of X09. -/
theorem singleSupply.{u} : SingleSupply.{u} := by
  intro α hα Ω _ P _ N B hm h f v S hS hG
  have hs := Cell.stored_meas hm
  have hf : Measurable f := hs.prodMap hs
  have hμ : (P.map h).prod (P.map h) = (P.prod P).map f := Measure.map_prod_map _ _ hs hs
  obtain ⟨read,he,hr⟩ := translatedInsertion.{u}
  obtain ⟨hM,k,-,hC⟩ := hr α hα Ω P N B hm
  change (∀ b : Band, 0 < b.span → ∀ o : Origin, ((P.map h).prod (P.map h)).map (read b o) =
    localLaw ((P.map h).prod (P.map h)) read b) at hM
  change ∀ (I : Type) [Fintype I] (r : I → Request),
    (∀ i, Admissible ((P.map h).prod (P.map h)) read (r i)) →
      FiniteChanges.{u} (P.prod P) f ((P.map h).prod (P.map h)) read k r at hC
  rw [hμ] at hM hC
  exact single_changes (fun X _ => CuttingPlanarity.cutting X) hS
    (clockLawSupply axisShift α Ω P N B hm) hG hf (AxisShift.quiet_pair hm) he hM hC

end TetrominoDeposition.Shells.Lines
