/- Le Chen. I12b sharp. Frequency at one origin. Adapted from Exchange.CutsOrigin. -/
module

public import TetrominoDeposition.Sh.UprightCutCount.Meet
public import TetrominoDeposition.Mix.PathSumCount
public import TetrominoDeposition.Graphical.Inputs
public import TetrominoDeposition.Cell.PowerReturnMove

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts.B2

open Shells Shells.Count
open Exchange Exchange.Moments
open Graphical (Clocks Counts Time)
open Cell (AxisZ)
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

open Variables (indices radius sampled excess good)

/-- Off a set of probability O(n^(-J)) at each origin. -/
theorem one_law {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N₀ : Ω → Counts} (h : Clocks P N₀)
    {S : Scales} {v d e p : ℝ} (hd : 0 < d) (hde : d < e) (hep : e < p)
    (hc : Swaps.Estimates.{u} S v) {J : ℝ} (hJ : 0 < J) :
    ∃ C A : ℝ, 10 ≤ C ∧ 0 < A ∧ ∀ᶠ n : ℝ in atTop, ∀ (N β ℓ : ℝ) (i x : ℤ) (L : Lists),
      Placed S (indices d e n) (n^p) N β ℓ i x L → ∀ F : Set AxisZ, MeasurableSet F →
        (∀ X ∈ F, RegularAxis X → Hit N β ℓ i x L X ∧
          Few (indices d e n) (((indices d e n).card+1)/2) fun j =>
            Counting.Evidence v N (radius j) (S.B (radius j)) (S.W (radius j)) C
              (centre (radius j) (S.W (radius j)) i x) X L.rewards) →
        ((P.map (Cell.stored N₀ (fun _ => full))).prod (P.map (Cell.stored N₀ (fun _ => full)))) F ≤
          ENNReal.ofReal (A*n^(-J)) := by
  have hN : MarkedClocks 1 P N₀ (fun _ => full) := Mix.plain_clocks h
  have he := (hd.trans hde).le
  have hs := Cell.stored_meas hN
  set f := Cell.stored N₀ (fun _ => full) with hh
  set Q := P.map f with hQd
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hf : MeasurePreserving f P Q := ⟨hs,rfl⟩
  have hff := hf.prod hf
  have hfm : MeasurePreserving (sampled f) ((P.prod P).prod (P.prod P))
      ((Q.prod Q).prod (Q.prod Q)) := hff.prod hff
  obtain ⟨ρ,hρ,hc⟩ := hc d e p hd hde hep
  obtain ⟨U,G,hL,hB⟩ := hc ρ hρ le_rfl
  obtain ⟨-,-,-,-,hF,hG⟩ := hL Ω P N₀ h
  obtain ⟨Z,A,hZ,hA,hF⟩ := hF (1/2) J (by norm_num) hJ
  obtain ⟨C₀,k,hC₀,hB⟩ := hB Z 30 1 hZ (by norm_num) one_pos
  set L₁ := C₀*(1+1+1)^k with hL₁
  have p1 : 0 ≤ L₁ := by positivity
  set L₂ := C₀*(1+(L₁+6)+1)^k with hL₂
  have p2 : 0 ≤ L₂ := by positivity
  set L₃ := C₀*(1+(L₁+6)+(L₂+1))^k with hL₃
  have p3 : 0 ≤ L₃ := by positivity
  obtain ⟨δ₁,-,b1,-⟩ := hB 1 1 le_rfl le_rfl 1 one_pos
  obtain ⟨δ₂,-,b2,-⟩ := hB (L₁+6) 1 (by linarith) le_rfl 1 one_pos
  obtain ⟨δ₃,-,b3,-⟩ := hB (L₁+6) (L₂+1) (by linarith) (by linarith) 1 one_pos
  obtain ⟨T,hTm,hTr,hTl⟩ := axisShift.{u}
  refine ⟨10+L₁+L₂+L₃+2,A,by linarith,hA,?_⟩
  filter_upwards [b1,b2,b3,hF,eventually_ge_atTop 1] with n b1 b2 b3 hF hn N β ℓ i x L hp F hFm hX
  obtain ⟨hTp,hTa⟩ := hTl 1 Ω P N₀ (fun _ => full) hN (-(i:ℝ)) (-x)
  obtain ⟨hEm,hEp⟩ := hF Z le_rfl 1 le_rfl
  have hfst : MeasurePreserving (fun w : (Ω × Ω) × (Ω × Ω) => T (-(i:ℝ)) (-x) (sampled f w).1)
      ((P.prod P).prod (P.prod P)) (Q.prod Q) :=
    hTp.comp (hff.comp measurePreserving_fst)
  rw [← hfst.measure_preimage hFm.nullMeasurableSet]
  have hle : ((P.prod P).prod (P.prod P)) ((fun w => T (-(i:ℝ)) (-x) (sampled f w).1) ⁻¹' F) ≤
      ((P.prod P).prod (P.prod P)) (sampled f ⁻¹' excess U ρ Z 1 d e n (1/2)) := by
    refine measure_mono_ae ?_
    have r1 := Measure.quasiMeasurePreserving_fst (μ := P.prod P) (ν := P.prod P) |>.ae
      ((AxisShift.quiet_pair hN 0).mono fun _ k => k.1)
    have r2 := Measure.quasiMeasurePreserving_fst (μ := P.prod P) (ν := P.prod P) |>.ae hTa
    filter_upwards [hG 1 le_rfl,r1,r2] with w g1 g2 g3 g4
    by_contra hno
    have hreg : RegularAxis (sampled f w).1 := g2
    obtain ⟨hmet,hfew⟩ := hX _ g4 (hTr _ _ _ hreg).1
    have hrel : Rel (-(i:ℝ)) x (T (-(i:ℝ)) (-x) (sampled f w).1) (sampled f w).1 := by
      intro t m c
      have := g3 t (m+x) c
      rw [add_neg_cancel_right] at this
      exact this.symm
    have hno' : ¬ (1/2:ℝ)*((indices d e n).card:ℝ) <
        (((indices d e n).filter fun j => ¬ sampled f w ∈ good U ρ Z 1 j).card:ℝ) := hno
    refine half_good hno' (few_mono (fun j hj hgj => ?_) hfew)
    obtain ⟨r1,r2⟩ := index_radius hn he hj
    have c1 := b1 1 le_rfl j r1 r2 _ g1 hgj [] (by simp) true none
    have c2 := b2 1 le_rfl j r1 r2 _ g1 hgj [] (by simp) true none
    have c3 := b3 1 le_rfl j r1 r2 _ g1 hgj [] (by simp) true none
    exact hit_evidence (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) hp hrel p1 (by linarith) (by linarith)
      (by linarith) hmet hj ⟨⟨δ₁,c1.2.2⟩,⟨δ₂,c2.2.1⟩,⟨δ₃,c3.1⟩⟩
  refine hle.trans ?_
  rw [hfm.measure_preimage hEm.nullMeasurableSet,← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hEp


/-- The record law is common to all spaces, so the frequency constants
can be chosen on one realization before seeing the query clocks. -/
theorem common_origin {S : Scales} {v d e p : ℝ} (hd : 0 < d) (hde : d < e) (hep : e < p)
    (hc : Swaps.Estimates.{u} S v) {J : ℝ} (hJ : 0 < J) :
    ∃ C A : ℝ, 10 ≤ C ∧ 0 < A ∧ ∀ᶠ n : ℝ in atTop, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N₀ : Ω → Counts), Clocks P N₀ → ∀ (N β ℓ : ℝ) (i x : ℤ) (L : Lists),
      Placed S (indices d e n) (n^p) N β ℓ i x L → ∀ F : Set AxisZ, MeasurableSet F →
        (∀ X ∈ F, RegularAxis X → Hit N β ℓ i x L X ∧
          Few (indices d e n) (((indices d e n).card+1)/2) fun j =>
            Counting.Evidence v N (radius j) (S.B (radius j)) (S.W (radius j)) C
              (centre (radius j) (S.W (radius j)) i x) X L.rewards) →
        ((P.map (Cell.stored N₀ (fun _ => full))).prod (P.map (Cell.stored N₀ (fun _ => full)))) F ≤
          ENNReal.ofReal (A*n^(-J)) := by
  obtain ⟨Ξ,_,Q,_,M,_,hM⟩ := Graphical.inputs_exist.{u} (Measure.dirac (0,true))
  obtain ⟨C,A,hC,hA,h⟩ := one_law hM.1 hd hde hep hc hJ
  refine ⟨C,A,hC,hA,?_⟩
  filter_upwards [h] with n hn Ω _ P _ N hN
  have eq : P.map (Cell.stored N (fun _ => full)) = Q.map (Cell.stored M (fun _ => full)) :=
    ((Cell.Return.field_law (Mix.plain_clocks hN) (Mix.plain_clocks hM.1)).comp Cell.store_meas).map_eq
  rw [eq]
  exact hn

end TetrominoDeposition.Sh.Upright.Cuts.B2
