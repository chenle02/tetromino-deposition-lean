/-
Le Chen. The join J6: one event of the given clocks for all rounded cuts. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Exchange.OptionsCutsTarget
public import TetrominoDeposition.Exchange.OptionsHalf

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ Copies)
open Cell.Chord (Film frames flags)
open Shells
open Shells.Variables

namespace Cuts

lemma inSpan_iff {lo hi t : ℝ} (h₁ : t ≠ lo) (h₂ : t ≠ hi) : InSpan lo hi t ↔ t ∈ Ioo lo hi :=
  ⟨fun h => ⟨lt_of_le_of_ne h.mem.1 h₁.symm,lt_of_le_of_ne h.mem.2 h₂⟩,inSpan_of⟩

/-- The filling seen from the cut (t,x). The end points of the box carry no launch, since the
rule for the end points depends on the origin. -/
lemma fill_seen {lo hi t : ℝ} (hab : lo ≤ hi) {x : ℤ} {F : Set ℤ} {X Y X' Y' : AxisZ}
    (hs : Safe X Y) (hs' : Safe X' Y') (hX : SeenFrom t x X' X) (hY : SeenFrom t x Y' Y)
    (h₁ : ∀ z, ¬ Launch X lo z) (h₂ : ∀ z, ¬ Launch X hi z)
    (h₃ : ∀ z, ¬ Launch Y lo z) (h₄ : ∀ z, ¬ Launch Y hi z) :
    SeenFrom t x (fillBox (lo-t) (hi-t) {k | k+x ∈ F} X' Y') (fillBox lo hi F X Y) := by
  classical
  intro s k e
  rw [fill_launch hab F hs,fill_launch (by linarith) _ hs',← hX s k e,← hY s k e]
  by_cases k₁ : s+t = lo
  · rw [k₁]
    simp only [h₁,h₃,ite_self]
  by_cases k₂ : s+t = hi
  · rw [k₂]
    simp only [h₂,h₄,ite_self]
  have hi' : InSpan lo hi (s+t) ↔ InSpan (lo-t) (hi-t) s := by
    rw [inSpan_iff k₁ k₂,inSpan_iff (fun h => k₁ (by linarith)) (fun h => k₂ (by linarith))]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  simp only [hi',mem_ofPred_eq]

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

/-- At a fixed time almost surely nothing is launched. -/
lemma still (hρ : MarkedClocks α ρ frames flags) (s : ℝ) :
    ∀ᵐ w ∂ρ.prod ρ, ∀ z, ¬ Launch (axis w) s z := by
  obtain ⟨Φ,-,he⟩ := film_shift hρ s 0
  filter_upwards [he] with w hw z hz
  refine CuttingPlanarity.launch_ne_zero ((hw.2 0 z.1 z.2).mpr ?_) rfl
  rw [zero_add,add_zero]
  exact hz

/-- One radius at one cut. The film a gives the system, and a' the same system seen from the
cut. The new clocks are moved to the cut by Ψ. -/
lemma cut_sound (hρ : MarkedClocks α ρ frames flags) {U : Readers} {G : Set Copies}
    {r Z D p lo hi t : ℝ} {F : Set ℤ} {j : ℕ} {x : ℤ} (hab : lo ≤ hi)
    (hU : MeasurableSet (good U r Z D j)) (hp : p < 1) {Ψ : Film × Film → Film × Film}
    (hΨ : MeasurePreserving Ψ (ρ.prod ρ) (ρ.prod ρ))
    (hψ : ∀ᵐ w ∂ρ.prod ρ, SeenFrom t x (axis (Ψ w)) (axis w)) {a a' : Film × Film}
    (hs : SeenFrom t x (axis a') (axis a)) (hr : RegularAxis (axis a'))
    (s₁ : ∀ᵐ y ∂ρ.prod ρ, Safe (axis a) (axis y)) (s₂ : ∀ᵐ y ∂ρ.prod ρ, Safe (axis a') (axis y))
    (e₁ : ∀ z, ¬ Launch (axis a) lo z) (e₂ : ∀ z, ¬ Launch (axis a) hi z)
    (h₁ : ∀ᵐ z ∂ρ.prod ρ, (axis a',axis z) ∈ G)
    (h₂ : ∀ᵐ u ∂(ρ.prod ρ).prod (ρ.prod ρ),
      (fillBox (lo-t) (hi-t) {k | k+x ∈ F} (axis a') (axis u.1),axis u.2) ∈ G)
    (hL : Likely ((ρ.map half).prod (ρ.map half)) U r Z D p (lo-t) (hi-t) {k | k+x ∈ F} j
      (axis a')) :
    Sound U G r Z D j t x (axis a) ∧
      (ρ.prod ρ) {y | ¬ Sound U G r Z D j t x (fillBox lo hi F (axis a) (axis y))} ≤
        ENNReal.ofReal p := by
  obtain ⟨⟨z,hz⟩,hbad⟩ := likely_film hρ hU hp h₁ h₂ hL
  refine ⟨⟨_,_,hr,hs,hz⟩,?_⟩
  set V := {u : (Film × Film) × (Film × Film) |
    ¬ ((fillBox (lo-t) (hi-t) {k | k+x ∈ F} (axis a') (axis u.1),axis u.2) ∈ G ∧
      (fillBox (lo-t) (hi-t) {k | k+x ∈ F} (axis a') (axis u.1),axis u.2) ∈ good U r Z D j)}
  let W := {y : Film × Film | ∀ v, (y,v) ∈ V}
  have hW : (ρ.prod ρ) W ≤ ENNReal.ofReal p := by
    calc _ = ((ρ.prod ρ).prod (ρ.prod ρ)) (W ×ˢ univ) := by
          rw [Measure.prod_prod,measure_univ,mul_one]
      _ ≤ ((ρ.prod ρ).prod (ρ.prod ρ)) V := measure_mono fun u hu => hu.1 u.2
      _ ≤ _ := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
          (measureReal_nonneg.trans hbad)).mpr hbad
  refine (measure_mono_ae ?_).trans ((preimage_le hΨ W).trans hW)
  filter_upwards [hψ,s₁,hΨ.quasiMeasurePreserving.ae s₂,still hρ lo,still hρ hi]
    with y k₁ k₂ k₃ k₄ k₅ hy v
  by_contra hv
  have hv' := not_not.mp hv
  exact hy ⟨_,_,fill_safe _ _ _ k₃,fill_seen hab k₂ k₃ hs k₁ e₁ e₂ k₄ k₅,hv'⟩

end Cuts

open Cuts

theorem roundedSupply.{u} : RoundedSupply.{u} := by
  classical
  intro α Ω _ P _ N B ρ _ hN hρ
  rw [half_law hN hρ]
  intro Q μ b U G r d e hr hd hde hl he hf hG p η A hp hp1 hη hA
  obtain ⟨Z₀,K,hZ₀,hK,hn⟩ := badCut_films hρ hr hd hde hl he hf 1 p η (A+1) hp hη (by linarith)
  refine ⟨Z₀,K,hZ₀,hK,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hn,eventually_ge_atTop 1]
    with n hn hn1 Z hZ D hD I lo hi F T₀ R H hR _ hI hlh
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have : IsProbabilityMeasure (ρ.map half) := stored_probability hρ
  have hh : MeasurePreserving half ρ (ρ.map half) := ⟨Cell.stored_meas hρ,rfl⟩
  have ha : MeasurePreserving axis (ρ.prod ρ) μ := hh.prod hh
  -- the given clocks on films, and the two changes of origin
  obtain ⟨f,mf,ef⟩ := Cell.Chord.onto_model hN hρ
  have hread : ∀ᵐ ω ∂P, frames (f ω) = N ω ∧ flags (f ω) = B ω := by
    filter_upwards [ef] with ω hω
    exact ⟨congrArg Prod.fst hω,congrArg (fun r : Cell.Catalogue => fun p => (r.2 p).2) hω⟩
  obtain ⟨Φ,mΦ,eΦ⟩ := film_shift hρ (-(H.toNNReal:ℝ)) 0
  choose Ψ mΨ eΨ using fun i : ℝ × ℤ => film_shift hρ i.1 i.2
  have seen (i : ℝ × ℤ) : ∀ᵐ w ∂ρ.prod ρ, SeenFrom i.1 i.2 (axis (Ψ i w)) (axis w) :=
    (eΨ i).mono fun w hw t k e => (hw.2 t k e).symm
  let T : ℝ × ℤ → Set (Film × Film) := fun i => axis ⁻¹' BadCut μ U r Z D p η
    (fun j => lo i j - i.1) (fun j => hi i j - i.1) (fun j => {k | k+i.2 ∈ F i j}) (indices d e n)
  have hT i : (ρ.prod ρ) (T i) ≤ ENNReal.ofReal (K * (n:ℝ)^(-(A+1))) := by
    refine (measure_mono ?_).trans (hn Z hZ D hD (fun _ j => lo i j - i.1)
      (fun _ j => hi i j - i.1) fun _ j => {k | k+i.2 ∈ F i j})
    exact subset_iUnion_of_subset 0 Subset.rfl
  have safe : ∀ᵐ x ∂ρ.prod ρ, ∀ᵐ y ∂ρ.prod ρ, Safe (axis x) (axis y) :=
    Measure.ae_ae_of_ae_prod (safe_ae hρ)
  let g : ℝ × ℤ → Film × Film → Prop := fun i w =>
    (RegularAxis (axis (Φ w)) ∧ ∀ t k e, Launch (axis (Φ w)) t (k,e) ↔
      Launch (axis w) (t+-(H.toNNReal:ℝ)) (k+0,e)) ∧
    (R (axis (Φ w)) ∧ (∀ᵐ y ∂ρ.prod ρ, Safe (axis (Φ w)) (axis y)) ∧
      ∀ j, (∀ z, ¬ Launch (axis (Φ w)) (lo i j) z) ∧ ∀ z, ¬ Launch (axis (Φ w)) (hi i j) z) ∧
    (RegularAxis (axis (Ψ i (Φ w))) ∧ SeenFrom i.1 i.2 (axis (Ψ i (Φ w))) (axis (Φ w))) ∧
    (∀ᵐ y ∂ρ.prod ρ, Safe (axis (Ψ i (Φ w))) (axis y)) ∧
    (∀ᵐ z ∂ρ.prod ρ, (axis (Ψ i (Φ w)),axis z) ∈ G D) ∧
      ∀ j, ∀ᵐ u ∂(ρ.prod ρ).prod (ρ.prod ρ), (fillBox (lo i j - i.1) (hi i j - i.1)
        {k | k+i.2 ∈ F i j} (axis (Ψ i (Φ w))) (axis u.1),axis u.2) ∈ G D
  have hg i : ∀ᵐ w ∂(ρ.prod ρ), g i w := by
    have q := mΦ.quasiMeasurePreserving
    have q' := (mΨ i).quasiMeasurePreserving
    have k₀ : ∀ᵐ w ∂ρ.prod ρ, RegularAxis (axis (Ψ i w)) ∧
        SeenFrom i.1 i.2 (axis (Ψ i w)) (axis w) := by
      filter_upwards [eΨ i,seen i] with w k₁ k₂
      exact ⟨k₁.1,k₂⟩
    exact eΦ.and ((q.ae (hR.and (safe.and (ae_all_iff.mpr fun j =>
      (still hρ (lo i j)).and (still hρ (hi i j)))))).and ((q.ae k₀).and
        ((q.ae (q'.ae safe)).and (q.ae (q'.ae (film_good hρ _ _ _ (hG D hD)))))))
  obtain ⟨E,mE,hE,hgood⟩ := half_shared mf {w | axis (Φ w) ∈ T₀} I
    (fun i => (mΨ i).comp mΦ) T hg hread
  refine ⟨E,mE,hE.trans (mul_le_mul' le_rfl (add_le_add ?_ ?_)),fun ω hω i hi' => ?_⟩
  · exact preimage_le (ha.comp mΦ) T₀
  · calc _ ≤ ∑ _i ∈ I, ENNReal.ofReal (K * (n:ℝ)^(-(A+1))) := Finset.sum_le_sum fun i _ => hT i
      _ = ENNReal.ofReal ((I.card:ℝ) * (K * (n:ℝ)^(-(A+1)))) := by
          rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg I.card),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ (n:ℝ)^A * (K * (n:ℝ)^(-(A+1))) :=
                mul_le_mul_of_nonneg_right hI (by positivity)
            _ = K * ((n:ℝ)^A * (n:ℝ)^(-(A+1))) := by ring
            _ = _ := by
                rw [← Real.rpow_add hn0]
                congr 2
                ring
  · obtain ⟨hω₁,hω₂⟩ := hgood ω hω
    obtain ⟨y,n₀,n₁,⟨k₁,k₂⟩,⟨k₃,k₄,k₅⟩,⟨k₆,k₇⟩,k₈,k₉,k₁₀⟩ := hω₂ i hi'
    refine ⟨axis (Φ (y,f ω)),fun t ht k e => ?_,k₁,k₃,n₀,?_⟩
    · rw [k₂ (t+H.toNNReal) k e]
      have e1 : t+(H.toNNReal:ℝ)+-(H.toNNReal:ℝ) = t := by ring
      rw [e1,add_zero,← hω₁.1,← hω₁.2]
      simp only [Launch,ite_eq_right ht.not_gt]
      rfl
    · refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun j hj => ?_)) (not_lt.mp n₁)
      obtain ⟨hj₁,hj₂⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hj₁,fun hL => hj₂ ?_⟩
      exact cut_sound hρ (hlh i j) (hl.split D hD r Z 0 j).2.2.2.1 hp1 (mΨ i) (seen i) k₇ k₆ k₄ k₈
        (k₅ j).1 (k₅ j).2 k₉ (k₁₀ j) hL

end TetrominoDeposition.Exchange
