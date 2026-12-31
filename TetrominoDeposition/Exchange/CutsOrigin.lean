/-
Le Chen. Count moments. At one origin a counted pair has evidence at half of the scales,
off a rare event. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CutsRead
public import TetrominoDeposition.Shells.Variables.Target
public import TetrominoDeposition.Shells.AxisShift.Closure

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Exchange.Moments

open Shells Shells.Count
open Shells.Variables (Scales Readers indices radius excess good OnGood sampled side assign)
open Cell (AxisZ Copies)
open Graphical (Counts)

lemma index_radius {d e n : ℝ} (hn : 1 ≤ n) (he : 0 ≤ e) {j : ℕ} (hj : j ∈ indices d e n) :
    n^d ≤ radius j ∧ radius j ≤ n^e := by
  have hn0 : 0 < n := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn
  obtain ⟨h1,h3⟩ := Finset.mem_Ico.mp hj
  have h4 := Nat.ceil_le.mp h1
  have h5 : (j:ℝ) ≤ e*Real.log n/Real.log 2 :=
    (Nat.le_floor_iff (by positivity)).mp (Nat.lt_succ_iff.mp h3)
  rw [div_le_iff₀ h2] at h4
  rw [le_div_iff₀ h2] at h5
  have hr : radius j = Real.exp (j*Real.log 2) := by
    rw [radius,← Real.exp_log (show (0:ℝ) < 2^j by positivity),Real.log_pow]
  rw [hr,Real.rpow_def_of_pos hn0,Real.rpow_def_of_pos hn0,Real.exp_le_exp,Real.exp_le_exp]
  constructor <;> linarith

/-- More than half of the scales are good unless the excess occurs. -/
lemma half_good {I : Finset ℕ} {A : ℕ → Prop}
    (h : ¬ (1/2:ℝ)*(I.card:ℝ) < ((I.filter fun j => ¬ A j).card:ℝ)) :
    ¬ Few I ((I.card+1)/2) A := by
  have h1 := Finset.card_filter_add_card_filter_not (s := I) A
  have h2 : 2*(I.filter fun j => ¬ A j).card ≤ I.card := by
    have : 2*((I.filter fun j => ¬ A j).card:ℝ) ≤ I.card := by linarith [not_lt.mp h]
    exact_mod_cast this
  unfold Few
  omega

lemma few_mono {I : Finset ℕ} {m : ℕ} {A B : ℕ → Prop} (h : ∀ j ∈ I, A j → B j)
    (hB : Few I m B) : Few I m A :=
  (Finset.card_le_card fun j hj => by
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1,h j hj.1 hj.2⟩).trans_lt hB

/-- What is asked of the size, the origin and the lists. -/
structure Placed (S : Scales) (I : Finset ℕ) (R N β ℓ : ℝ) (i x : ℤ) (L : Lists) : Prop where
  start : 0 ≤ i
  top : (i:ℝ) ≤ N
  long : N ≤ R
  site : ∀ j k, |((L.site j k - x:ℤ):ℝ)| ≤ R
  room : ∀ j ∈ I, 30*radius j ≤ i
  slack : ∀ j ∈ I, β ≤ S.B (radius j) ∧ 0 < S.B (radius j)
  width : ∀ j ∈ I, ℓ ≤ S.W (radius j) ∧ 1 ≤ S.W (radius j)

/-- A pair at one origin has evidence at each scale with the path bounds. -/
lemma met_evidence {S : Scales} {I : Finset ℕ} {R N β ℓ v L₁ L₂ L₃ C : ℝ} {i x : ℤ} {L : Lists}
    (hp : Placed S I R N β ℓ i x L) {X Y : AxisZ} (hY : Rel (-(i:ℝ)) x X Y)
    (hL₁ : 0 ≤ L₁) (h1 : L₁+2 ≤ C) (h2 : L₂ ≤ C) (h3 : L₃+2 ≤ C)
    (hm : Met N β ℓ i x L X) {j : ℕ} (hj : j ∈ I)
    (h : Near Y v (radius j) (S.W (radius j)) (S.B (radius j)) L₁ L₂ L₃ R) :
    Evidence v N (radius j) (S.B (radius j)) (S.W (radius j)) C
      (centre (radius j) (S.W (radius j)) i x) X L.rewards := by
  obtain ⟨t,⟨ht,htN⟩,q,hE,hq⟩ := hm
  have hi : (0:ℝ) ≤ i := by exact_mod_cast hp.start
  refine evidence_of h hY (one_le_pow₀ one_le_two) (hp.width j hj).2 (hp.slack j hj).2
    (hp.room j hj) hp.top hp.long hL₁ h1 h2 h3 (hp.slack j hj).1 (hp.width j hj).1
    ⟨ht.1,ht.2.le⟩ hp.site hE fun k => ⟨contender_top.mp (hq k).1,before t,?_,rfl,?_⟩
  · obtain ⟨⟨_,⟨_,_,_,⟨hw,_⟩,_⟩,_⟩,-⟩ := hq k
    exact (whole_on hw).mpr ⟨.inl rfl,hi.trans ht.1,htN⟩
  · obtain ⟨⟨_,⟨_,_,_,⟨hw,_⟩,_⟩,_⟩,hn⟩ := hq k
    have := hn (before t) ((whole_on hw).mpr ⟨.inl rfl,hi.trans ht.1,htN⟩) (by
      change (t:ℝ) ∈ Icc ((t:ℝ)-8*0) ((t:ℝ)+8*0)
      simp)
    change |_-(x:ℝ)| ≤ ℓ*1 at this
    rwa [mul_one] at this

/-- Off a set of probability O(n^(-J)) at each origin. -/
theorem origin_rare.{u} {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N₀ : Ω → Counts} {B : Ω → Cell.Bits} (hN : MarkedClocks α P N₀ B)
    {S : Scales} {v d e p : ℝ} (he : 0 ≤ e)
    (hc : Variables.Conclusion P (Cell.stored N₀ B) S v d e p) {J : ℝ} (hJ : 0 < J) :
    ∃ C A : ℝ, 10 ≤ C ∧ 0 < A ∧ ∀ᶠ n : ℝ in atTop, ∀ (N β ℓ : ℝ) (i x : ℤ) (L : Lists),
      Placed S (indices d e n) (n^p) N β ℓ i x L → ∀ F : Set AxisZ, MeasurableSet F →
        (∀ X ∈ F, RegularAxis X → Met N β ℓ i x L X ∧
          Few (indices d e n) (((indices d e n).card+1)/2) fun j =>
            Evidence v N (radius j) (S.B (radius j)) (S.W (radius j)) C
              (centre (radius j) (S.W (radius j)) i x) X L.rewards) →
        ((P.map (Cell.stored N₀ B)).prod (P.map (Cell.stored N₀ B))) F ≤
          ENNReal.ofReal (A*n^(-J)) := by
  have hs := Cell.stored_meas hN
  set h := Cell.stored N₀ B with hh
  set Q := P.map h with hQd
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hf : MeasurePreserving h P Q := ⟨hs,rfl⟩
  have hff := hf.prod hf
  have hfm : MeasurePreserving (sampled h) ((P.prod P).prod (P.prod P))
      ((Q.prod Q).prod (Q.prod Q)) := hff.prod hff
  obtain ⟨ρ,hρ,hc⟩ := hc
  obtain ⟨U,G,-,-,-,hF,hG,hB⟩ := hc ρ hρ le_rfl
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
  obtain ⟨hTp,hTa⟩ := hTl α Ω P N₀ B hN (-(i:ℝ)) (-x)
  obtain ⟨hEm,hEp⟩ := hF Z le_rfl 1 le_rfl
  have hfst : MeasurePreserving (fun w : (Ω × Ω) × (Ω × Ω) => T (-(i:ℝ)) (-x) (sampled h w).1)
      ((P.prod P).prod (P.prod P)) (Q.prod Q) :=
    hTp.comp (hff.comp measurePreserving_fst)
  rw [← hfst.measure_preimage hFm.nullMeasurableSet]
  have hle : ((P.prod P).prod (P.prod P)) ((fun w => T (-(i:ℝ)) (-x) (sampled h w).1) ⁻¹' F) ≤
      ((P.prod P).prod (P.prod P)) (sampled h ⁻¹' excess U ρ Z 1 d e n (1/2)) := by
    refine measure_mono_ae ?_
    have r1 := Measure.quasiMeasurePreserving_fst (μ := P.prod P) (ν := P.prod P) |>.ae
      ((AxisShift.quiet_pair hN 0).mono fun _ k => k.1)
    have r2 := Measure.quasiMeasurePreserving_fst (μ := P.prod P) (ν := P.prod P) |>.ae hTa
    filter_upwards [hG 1 le_rfl,r1,r2] with w g1 g2 g3 g4
    by_contra hno
    have hreg : RegularAxis (sampled h w).1 := g2
    obtain ⟨hmet,hfew⟩ := hX _ g4 (hTr _ _ _ hreg).1
    have hrel : Rel (-(i:ℝ)) x (T (-(i:ℝ)) (-x) (sampled h w).1) (sampled h w).1 := by
      intro t m c
      have := g3 t (m+x) c
      rw [add_neg_cancel_right] at this
      exact this.symm
    have hno' : ¬ (1/2:ℝ)*((indices d e n).card:ℝ) <
        (((indices d e n).filter fun j => ¬ sampled h w ∈ good U ρ Z 1 j).card:ℝ) := hno
    refine half_good hno' (few_mono (fun j hj hgj => ?_) hfew)
    obtain ⟨r1,r2⟩ := index_radius hn he hj
    have c1 := b1 1 le_rfl j r1 r2 _ g1 hgj [] (by simp) true none
    have c2 := b2 1 le_rfl j r1 r2 _ g1 hgj [] (by simp) true none
    have c3 := b3 1 le_rfl j r1 r2 _ g1 hgj [] (by simp) true none
    exact met_evidence (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) hp hrel p1 (by linarith) (by linarith)
      (by linarith) hmet hj ⟨⟨δ₁,c1.2.2⟩,⟨δ₂,c2.2.1⟩,⟨δ₃,c3.1⟩⟩
  refine hle.trans ?_
  rw [hfm.measure_preimage hEm.nullMeasurableSet,← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hEp

end TetrominoDeposition.Exchange.Moments
