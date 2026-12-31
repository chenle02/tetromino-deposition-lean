/-
Le Chen. Unit (iii) AffineTails lower tail: one-stop low-window probability
bound (`1/4`) from the first conjunct (`firstEvent` bound) and the `hn` Markov
bound. On a first stop at physical cut `c` for suffix windows `(c, e0]`, a full
window `(a0, e0]` that is not low at quarter threshold forces, off `prefBadAll`
at the deterministic centre `c₀ = y + ν*(e0 - c)`, a contradiction. That prefix
event is read on `X.past (α * (c:ℝ))`, the first-stop set on
`X.future (α * (c:ℝ))`, and their independence at the deterministic clock cut
`α * (c:ℝ)` comes from `Diagram.clock_cut lineInput` (`MarkedClocks` past/future
independence).
-/

module

public import TetrominoDeposition.Speed.AffineTails.LTGridFirst
public import TetrominoDeposition.Speed.AffineTails.LTMarkov

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal
open TetrominoDeposition.Graphical TetrominoDeposition.Cell
open TetrominoDeposition.Ages

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

universe v

lemma shortfall_combine_arith_lt {A D t rc_l rc_r hfrac : ℝ} (hA : (16 : ℝ) ≤ A) (hD : 0 < D)
    (hh : 0 < hfrac) (hr1 : rc_r < -(A * D)) (hr2 : rc_r + (hfrac / 2) * t ≤ A * D)
    (hl : rc_l ≤ (A / 8 + 9 / 8) * D + (hfrac / 8) * t) :
    rc_l + rc_r < -(A * D / 4) := by
  have hAD := mul_le_mul_of_nonneg_right hA hD.le
  by_cases hb : t ≤ 4 * A * D / hfrac
  · have hmul := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ hfrac / 8 by linarith only [hh])
    have hval : (hfrac / 8) * (4 * A * D / hfrac) = A * D / 2 := by
      field_simp
      ring
    rw [hval] at hmul
    nlinarith only [hr1, hl, hmul, hAD, hD.le]
  · have htb : 4 * A * D / hfrac < t := (not_le.mp hb)
    have hmul := mul_lt_mul_of_pos_left htb (show (0 : ℝ) < 3 * hfrac / 8 by linarith only [hh])
    have hval : (3 * hfrac / 8) * (4 * A * D / hfrac) = 3 * (A * D) / 2 := by
      field_simp
      ring
    rw [hval] at hmul
    nlinarith only [hr2, hl, hmul, hAD, hD.le]

lemma exists_exp_mul_small {K c ε : ℝ} (hK : 0 < K) (hc : 0 < c) (hε : 0 < ε) :
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → K * Real.exp (-(c * A)) ≤ ε := by
  refine ⟨K / (c * ε) + 1, ?_⟩
  intro A hA
  have hpos1 : (0 : ℝ) < K / (c * ε) := by positivity
  have hApos : (0 : ℝ) < A := by linarith only [hA, hpos1]
  have hcA : (0 : ℝ) < c * A := mul_pos hc hApos
  have hdiv : K / (c * ε) ≤ A := by linarith only [hA]
  have hKle : K ≤ A * (c * ε) := (div_le_iff₀ (mul_pos hc hε)).mp hdiv
  have hexp := Real.add_one_le_exp (c * A)
  have hexp_le : Real.exp (-(c * A)) ≤ 1 / (c * A) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hcA (by linarith only [hexp])
  calc K * Real.exp (-(c * A)) ≤ K * (1 / (c * A)) := mul_le_mul_of_nonneg_left hexp_le hK.le
    _ = K / (c * A) := by ring
    _ ≤ ε := (div_le_iff₀ hcA).mpr (by nlinarith only [hKle])

lemma toNNReal_le_time (t : Time) {x : ℝ} (hx : x ≤ (t : ℝ)) :
    Real.toNNReal x ≤ t := by
  have h := Real.toNNReal_mono hx
  rwa [Real.toNNReal_coe] at h

lemma cs_le_end (e0 : Time) {p : ℝ} (hp0 : 0 ≤ p) :
    Real.toNNReal ((e0 : ℝ) - p) ≤ e0 :=
  toNNReal_le_time e0 (by linarith only [hp0])

lemma cs_coe_real (e0 : Time) {p : ℝ} (hpE : p ≤ (e0 : ℝ)) :
    ((Real.toNNReal ((e0 : ℝ) - p) : Time) : ℝ) = (e0 : ℝ) - p :=
  Real.coe_toNNReal _ (sub_nonneg.mpr hpE)

section OneLow

variable {α : unitInterval} {S : Type v} [MeasurableSpace S] {P : Measure S}
  [IsProbabilityMeasure P] {N : S → Counts} {B : S → Bits} {read : Counts × Marks → ScoreField}

set_option maxHeartbeats 800000 in
lemma one_low_bound
    (hα : 0 < (α : ℝ))
    (hread_eq : ∀ n, good n → exactDepth n → ∀ b, read (n, b) = scores n b)
    (hM : MarkedClocks α P N B) (u ν h : ℝ) (hh : 0 < h) (hle : h ≤ 1)
    (hvel : ∀ θ : ℝ, |θ| ≤ h → velocity P N (marks ∘ B) (u + θ) =
      velocity P N (marks ∘ B) u + ν * θ)
    {C_N : ℝ} (hd : NearbySpec.{v} C_N)
    {C_F c_F D g T : ℝ} (hT : 1 ≤ T) (hC_F : 0 < C_F) (hc_F : 0 < c_F) (hD : 0 < D)
    (hg : g = velocity P N (marks ∘ B) u)
    (hDscale : D = horizonScale (affineMean P N B u) T)
    (hFbound : ∀ (s' : Time), (s' : ℝ) ≤ T → ∀ (m z : ℝ), 1 ≤ z →
      P.real (firstEvent N B u ν h g D m z s') ≤ C_F * Real.exp (-(c_F * z)))
    {A : ℝ} (hA16 : (16 : ℝ) ≤ A)
    (hCostP : (2 * C_F / (1 - Real.exp (-(c_F * h / 8)))) *
        Real.exp (-(c_F * (A / 8 + 1))) ≤ 1 / 32)
    (hCostB : C_F * Real.exp (-(c_F * A)) ≤ 1 / 16)
    (hCostM : (C_N * D) / (A * D / 4) ≤ 1 / 16)
    {e0 : Time} (y : ℤ) {s_d : ℝ} (hs0 : 0 ≤ s_d) (hse : s_d ≤ (e0 : ℝ)) (hsT : s_d ≤ T)
    (he0T : (e0 : ℝ) ≤ T) (G : Finset ℝ) (hG : ∀ p ∈ G, p ∈ Set.Icc 0 s_d) :
    P.real (⋃ p : ↥G,
      {ω : S | wScoreR P N B read u ν 0 y (wCT (Real.toNNReal ((e0 : ℝ) - p.val)) e0) ω <
        -(A * D)}) ≤ 1 / 4 := by
  classical
  have hA0 : (0 : ℝ) ≤ A := by linarith only [hA16]
  have hA1 : (1 : ℝ) ≤ A := by linarith only [hA16]
  have hRmark : (0 : ℝ) < A * D / 4 := by positivity
  have hexp_den : (0 : ℝ) < 1 - Real.exp (-(c_F * h / 8)) := by
    have hlt : Real.exp (-(c_F * h / 8)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith only [hc_F, hh])
    linarith only [hlt]
  set Cpref : ℝ := (2 * C_F / (1 - Real.exp (-(c_F * h / 8)))) *
    Real.exp (-(c_F * (A / 8 + 1))) with hCpref_def
  have hCpref0 : 0 ≤ Cpref := by
    rw [hCpref_def]
    apply mul_nonneg _ (Real.exp_pos _).le
    exact div_nonneg (by linarith only [hC_F]) hexp_den.le
  set a0 : Time := Real.toNNReal ((e0 : ℝ) - s_d) with ha0_def
  have ha0coe : (a0 : ℝ) = (e0 : ℝ) - s_d := by
    rw [ha0_def]
    exact Real.coe_toNNReal _ (sub_nonneg.mpr hse)
  set LowFull : Set S := {ω : S |
    wScoreR P N B read u ν 0 y (wCT a0 e0) ω < -(A * D / 4)} with hLowFull_def
  set FirstEv : Set S := firstEvent N B u ν h g D ((y : ℝ) - D) A e0 with hFirstEv_def
  set D_exc : Set S := LowFull ∪ FirstEv with hDexc_def
  let X := ltDiagram α hα P N B hM
  set famL : ↥G → Set S := fun p => {ω : S |
    wScoreR P N B read u ν 0 y (wCT (Real.toNNReal ((e0 : ℝ) - p.val)) e0) ω < -(A * D)}
    with hfamL_def
  have ha0_end : a0 ≤ e0 := cs_le_end e0 hs0
  have hmark : P.real LowFull ≤ (C_N * D) / (A * D / 4) := by
    have hsT_win : ((e0 - a0 : Time) : ℝ) ≤ T := by
      rw [NNReal.coe_sub ha0_end, ha0coe]
      linarith only [hsT]
    have hm := wScoreR_lt_markov hα hread_eq hM hd u ν h hh hvel hT ha0_end hsT_win y hRmark
    rw [← hLowFull_def] at hm
    rw [← hDscale] at hm
    exact hm
  have hFirst_le : P.real FirstEv ≤ C_F * Real.exp (-(c_F * A)) := by
    rw [hFirstEv_def]
    exact hFbound e0 he0T ((y : ℝ) - D) A hA1
  have hD_le : P.real D_exc ≤ 1 / 8 := by
    have hu := measureReal_union_le (μ := P) LowFull FirstEv
    rw [← hDexc_def] at hu
    linarith only [hu, hmark, hCostM, hFirst_le, hCostB]
  have hcomp : P.real (⋃ p : ↥G, famL p) ≤
      P.real D_exc + Cpref * P.real (⋃ p : ↥G, famL p) := by
    apply gStop_compare (P := P) (A' := famL) (D := D_exc) (C := Cpref)
    · intro p
      have hqG := hG p.val p.property
      have hreads : (ltDiagram α hα P N B hM).Reads
          ((ltDiagram α hα P N B hM).future
            ((α : ℝ) * ((Real.toNNReal ((e0 : ℝ) - p.val) : Time) : ℝ))) (gFirst famL p) := by
        apply gFirst_reads (A := famL) p
        intro q hq
        have hqG' := hG q.val q.property
        have hqR : (q.val : ℝ) ≤ (p.val : ℝ) := hq
        have hq_le_end : Real.toNNReal ((e0 : ℝ) - q.val) ≤ e0 := cs_le_end e0 hqG'.1
        have hcut0 : (0 : ℝ) ≤ ((Real.toNNReal ((e0 : ℝ) - p.val) : Time) : ℝ) := by
          rw [cs_coe_real e0 (le_trans hqG.2 hse)]
          linarith only [hqG.2, hse]
        have hc_le : ((Real.toNNReal ((e0 : ℝ) - p.val) : Time) : ℝ) ≤
            ((Real.toNNReal ((e0 : ℝ) - q.val) : Time) : ℝ) := by
          rw [cs_coe_real e0 (le_trans hqG.2 hse), cs_coe_real e0 (le_trans hqG'.2 hse)]
          linarith only [hqR]
        exact wCT_lt_reads_future hread_eq hM u ν (-(A * D)) y hq_le_end hcut0 hc_le
      exact hreads.nullSet (X.clock_cut lineInput.{v} _).2.1
    · intro p
      have hqG := hG p.val p.property
      have hp0 : (0 : ℝ) ≤ p.val := hqG.1
      have hpE : p.val ≤ (e0 : ℝ) := le_trans hqG.2 hse
      have hce : Real.toNNReal ((e0 : ℝ) - p.val) ≤ e0 := cs_le_end e0 hp0
      set cp : Time := Real.toNNReal ((e0 : ℝ) - p.val) with hcp_def
      have cpcoe : (cp : ℝ) = (e0 : ℝ) - p.val := cs_coe_real e0 hpE
      have ha0_cp : a0 ≤ cp := by
        rw [ha0_def, hcp_def]
        exact Real.toNNReal_mono (by linarith only [hqG.2])
      have ha0e0 : a0 ≤ e0 := le_trans ha0_cp hce
      have hcp0 : (0 : ℝ) ≤ (cp : ℝ) := by rw [cpcoe]; linarith only [hqG.2, hse]
      have hcpT : (cp : ℝ) ≤ T := by rw [cpcoe]; linarith only [hp0, he0T]
      have hBpref_reads : X.Reads (X.past ((α : ℝ) * (cp : ℝ)))
          (prefBadAll N B u ν h g D ((y : ℝ) + ν * ((e0 : ℝ) - (cp : ℝ))) A a0 cp) :=
        prefBadAll_reads_past hM u ν h g D _ A ha0_cp hcp0 le_rfl
      have hreadsT : X.Reads (X.future ((α : ℝ) * (cp : ℝ))) (gFirst famL p) := by
        apply gFirst_reads (A := famL) p
        intro q hq
        have hqG' := hG q.val q.property
        have hqR : (q.val : ℝ) ≤ (p.val : ℝ) := hq
        have hq_le_end : Real.toNNReal ((e0 : ℝ) - q.val) ≤ e0 := cs_le_end e0 hqG'.1
        have hc_le : (cp : ℝ) ≤ ((Real.toNNReal ((e0 : ℝ) - q.val) : Time) : ℝ) := by
          rw [cpcoe, cs_coe_real e0 (le_trans hqG'.2 hse)]
          linarith only [hqR]
        exact wCT_lt_reads_future hread_eq hM u ν (-(A * D)) y hq_le_end hcp0 hc_le
      have hi : IndepFun (X.past ((α : ℝ) * (cp : ℝ))) (X.future ((α : ℝ) * (cp : ℝ))) X.law :=
        (X.clock_cut lineInput.{v} ((α : ℝ) * (cp : ℝ))).2.2
      have hB_set := prefBadAll_prob_le (P := P) (N := N) (B := B)
        (u := u) (ν := ν) (h := h) (g := g) (D := D)
        (c₀ := (y : ℝ) + ν * ((e0 : ℝ) - (cp : ℝ))) (A := A) (a := a0) (t := cp)
        (C₁ := C_F) (c₁ := c_F) hC_F.le hc_F hA0 hh (by
          intro m z hz
          have hsub := innerBad_subset_firstEvent (N := N) (B := B) (u := u) (ν := ν)
            (h := h) (g := g) (D := D) (m := m) (z := z) ha0_cp
          exact le_trans (measureReal_mono hsub) (hFbound cp hcpT m z hz))
      have hincl : ∀ᵐ ω ∂P, ω ∈ gFirst famL p ∩ D_excᶜ →
          ω ∈ prefBadAll N B u ν h g D ((y : ℝ) + ν * ((e0 : ℝ) - (cp : ℝ))) A a0 cp ∩
            gFirst famL p := by
        filter_upwards [search_event (cell_inputs hM).1] with ω hω hmem
        refine ⟨?_, hmem.1⟩
        by_contra hnotpref
        have hnotD := hmem.2
        rw [hDexc_def] at hnotD
        have hlow : ¬ (wScoreR P N B read u ν 0 y (wCT a0 e0) ω < -(A * D / 4)) :=
          fun hlt => hnotD (Or.inl hlt)
        have hfull : -(A * D / 4) ≤ wScoreR P N B read u ν 0 y (wCT a0 e0) ω := le_of_not_gt hlow
        have hnotfirst : ω ∉ firstEvent N B u ν h g D ((y : ℝ) - D) A e0 :=
          fun hf => hnotD (Or.inr hf)
        have hnot_inner : ω ∉ innerBad N B u ν h g D ((y : ℝ) - D) A cp e0 :=
          fun hib => hnotfirst (innerBad_subset_firstEvent hce hib)
        have hsuf : wScoreR P N B read u ν 0 y (wCT cp e0) ω < -(A * D) := hmem.1.1
        obtain ⟨xin, qf, hpf, hfline⟩ :=
          max_witness_passage (w := (⟨(a0, e0), ha0e0⟩ : Window)) (u := u) (y := y) hω.1 hω.2
        obtain ⟨z, hzcut⟩ := exists_cut_site hω.1 ha0_cp hce xin y
        have hne_l : passage (N ω) (marks (B ω)) a0 cp xin z ≠ (⊥ : WithBot ℤ) := by
          intro hb
          rw [hb, hpf] at hzcut
          simp at hzcut
        have hne_r : passage (N ω) (marks (B ω)) cp e0 z y ≠ (⊥ : WithBot ℤ) := by
          intro hb
          rw [hb, hpf] at hzcut
          simp at hzcut
        obtain ⟨ql, hql⟩ := WithBot.ne_bot_iff_exists.mp hne_l
        obtain ⟨qr, hqr⟩ := WithBot.ne_bot_iff_exists.mp hne_r
        have hpql : passage (N ω) (marks (B ω)) a0 cp xin z = (↑ql : WithBot ℤ) := hql.symm
        have hpqr : passage (N ω) (marks (B ω)) cp e0 z y = (↑qr : WithBot ℤ) := hqr.symm
        have hqsum : ql + qr = qf := by
          have hc2 := hzcut
          rw [hpql, hpqr, hpf, ← WithBot.coe_add] at hc2
          exact_mod_cast hc2
        have hcomb : (ql : ℝ) + (qr : ℝ) = (qf : ℝ) := by exact_mod_cast hqsum
        set t := |(z : ℝ) - (y : ℝ) - ν * ((e0 : ℝ) - (cp : ℝ))| with ht_def
        set rc_r := (qr : ℝ) + u * ((z : ℝ) - (y : ℝ)) - ((e0 : ℝ) - (cp : ℝ)) * g with hrc_r_def
        set rc_l := (ql : ℝ) + u * ((xin : ℝ) - (z : ℝ)) - ((cp : ℝ) - (a0 : ℝ)) * g with hrc_l_def
        have hr1 : rc_r < -(A * D) := by
          have hrc : rc_r ≤ wScoreR P N B read u ν 0 y (wCT cp e0) ω := by
            rw [hrc_r_def, hg]
            exact rc_le_wScoreR hread_eq u ν hce hω.1 hω.2 hpqr
          exact lt_of_le_of_lt hrc hsuf
        have hr2 : rc_r + (h / 2) * t ≤ A * D := by
          have hinner := innerW_le_of_not_mem_innerBad (N := N) (B := B) (u := u) (ν := ν)
            (h := h) (g := g) (D := D) (m := (y : ℝ) - D) (z := A) (a := cp) (s' := e0)
            (x := z) (y := y) (q := qr) hnot_inner (by linarith only [hD])
            (by linarith only [hD]) hpqr
          unfold innerW at hinner
          rw [hrc_r_def, ht_def]
          linarith only [hinner]
        have hl : rc_l ≤ (A / 8 + 9 / 8) * D + (h / 8) * t := by
          have hpre := rc_le_of_not_mem_prefBadAll (N := N) (B := B) (u := u) (ν := ν)
            (h := h) (g := g) (D := D) (c₀ := (y : ℝ) + ν * ((e0 : ℝ) - (cp : ℝ))) (A := A)
            (a := a0) (t := cp) hD hh hle hnotpref hpql
          have habs : |(z : ℝ) - ((y : ℝ) + ν * ((e0 : ℝ) - (cp : ℝ)))| =
              |(z : ℝ) - (y : ℝ) - ν * ((e0 : ℝ) - (cp : ℝ))| := by
            congr 1
            ring
          rw [habs] at hpre
          rw [hrc_l_def, ht_def]
          exact hpre
        have hshort := shortfall_combine_arith_lt hA16 hD hh hr1 hr2 hl
        have hws := wScoreR_lineScore_eq (P := P) (N := N) (B := B) hread_eq u ν y ha0e0 hω.1 hω.2
        rw [← hg] at hws
        have hsum_eq : rc_l + rc_r = wScoreR P N B read u ν 0 y (wCT a0 e0) ω := by
          rw [hrc_l_def, hrc_r_def, hws, ← hfline, ← hcomb]
          ring
        linarith only [hfull, hsum_eq, hshort]
      have hP_le := real_le_of_ae_subset P hincl
      have hind := hBpref_reads.indep hreadsT hi
      have hind' : P.real (prefBadAll N B u ν h g D
          ((y : ℝ) + ν * ((e0 : ℝ) - (cp : ℝ))) A a0 cp ∩ gFirst famL p) =
          P.real (prefBadAll N B u ν h g D ((y : ℝ) + ν * ((e0 : ℝ) - (cp : ℝ))) A a0 cp) *
            P.real (gFirst famL p) := hind
      rw [hind'] at hP_le
      exact hP_le.trans (mul_le_mul_of_nonneg_right hB_set measureReal_nonneg)
  have hx0 : (0 : ℝ) ≤ P.real (⋃ p : ↥G, famL p) := measureReal_nonneg
  have hmul := mul_le_mul_of_nonneg_right hCostP hx0
  have hfin : P.real (⋃ p : ↥G, famL p) ≤ 1 / 4 := by
    linarith only [hcomp, hD_le, hmul]
  exact hfin

end OneLow

end AffineTails
end TetrominoDeposition.Speed
