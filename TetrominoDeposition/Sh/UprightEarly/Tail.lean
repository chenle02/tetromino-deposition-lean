/- Le Chen. I12b. One long chain controls the full sizes and the port. Cf. Exchange.CutsSizes. -/
module

public import TetrominoDeposition.Sh.UprightEarly.Starts
public import TetrominoDeposition.Sh.UprightEarly.Chains
public import TetrominoDeposition.Sh.UprightEarly.Sizes

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical Shells
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u


open Exchange.Sizes
variable {n : Counts} {m : ℕ}

lemma portReach {T : Time} {l : Ordered.Offers} {S R : ℝ} (hR : 0 ≤ R)
    (hj : |(l.j:ℝ)| ≤ S) (hs : ∀ i, |(l.site i:ℝ)| ≤ S) (hm : 4*(m:ℝ) ≤ R-S)
    (h : R < Bar.reachVal n Bar.edgeMarks T T l) : Long n T S m := by
  unfold Bar.reachVal at h
  have hne : {r : ℝ | ∃ (q : ℚ) (x st : ℤ), 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ T ∧
      (st = l.j ∨ ∃ k : Fin l.size, l.site k = st) ∧
      Cell.passage n Bar.edgeMarks (Real.toNNReal (T - (q : ℝ))) T x st ≠ ⊥ ∧
        r = |(x : ℝ)|}.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    rw [hn,Real.sSup_empty] at h
    exact absurd h (not_lt.mpr hR)
  obtain ⟨_,⟨q,x,st,_,_,hst,hp,rfl⟩,hx⟩ := exists_lt_of_lt_csSup hne h
  have hS : |(st:ℝ)| ≤ S := by
    rcases hst with rfl | ⟨i,rfl⟩
    exacts [hj,hs i]
  have hw : (Cell.weightsAt n Bar.edgeMarks (Real.toNNReal (T - (q : ℝ))) T x st).Nonempty := by
    by_contra hn
    exact hp (by simp [Cell.passage,hn])
  obtain ⟨v,cs,hr⟩ := hw
  obtain ⟨hc,hd⟩ := route_chain hr
  refine ⟨st,hS,chain_mono (chain_early (chain_short hc ?_) (zero_le))
    (Ioc_subset_Ioc_left (zero_le))⟩
  have hd' : |(x:ℝ)-st| ≤ 4*(cs.length:ℝ) := by exact_mod_cast hd
  have ht : |(x:ℝ)| ≤ |(x:ℝ)-st| + |(st:ℝ)| := by simpa using abs_add_le ((x:ℝ)-st) st
  have : (m:ℝ) ≤ cs.length := by linarith
  exact_mod_cast this

lemma portSteps {T : Time} {l : Ordered.Offers} {R K : ℝ} (hK : 0 ≤ K)
    (hr : Bar.reachVal n Bar.edgeMarks T T l ≤ R) (hm : (m:ℝ) ≤ K)
    (h : K < Bar.stepsVal n Bar.edgeMarks T T l) : Long n T (R+5) m := by
  unfold Bar.stepsVal at h
  dsimp only at h
  obtain ⟨_,⟨sR,tR,x,k,h0,_,h2,hx,hc,rfl⟩,hk⟩ := exists_lt_of_lt_csSup (by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    rw [hn,Real.sSup_empty] at h
    exact absurd h (not_lt.mpr hK)) h
  refine ⟨x,hx.trans (by linarith),chain_mono (chain_early (chain_short hc ?_) (zero_le))
    (Ioc_subset_Ioc (zero_le) ?_)⟩
  · have : (m:ℝ) ≤ ((k+1:ℕ):ℝ) := hm.trans hk.le
    exact_mod_cast this
  · exact Real.toNNReal_le_iff_le_coe.mpr h2


lemma actualLong (P : UprightPaths.{u}) {d : Data} (hn : good n)
    (hs : Starts d) {K J M : ℝ} (h : d.Sizes n K J) (ht : 0 ≤ M)
    (hm : 4 * (m : ℝ) ≤ M/2 - d.H) (hb : M < K+J) : Long n d.H (M/2+5) m := by
  have hh : 0 ≤ (d.H : ℝ) := d.H.2
  by_cases hk : K ≤ M/2
  · obtain ⟨a,b,hab,ha,_,p,hp,hi,he⟩ := h.2.1
    have hc := (Search.segment hn
      (show Span (pre d.H) a from ⟨(whole d).1,hab.1,ha,hab.2.2.1.trans hab.2.2.2⟩) hab hp).1
    rw [(((P.geometry.2 _ hn).2 _ _ hab).2.2 p hp).1] at he
    refine ⟨_,hi.trans (by linarith),chain_short hc ?_⟩
    exact_mod_cast (show (m:ℝ) ≤ p.steps.length by linarith)
  obtain ⟨p,hp,hi,c,hc,he⟩ := h.1.1
  obtain ⟨hq,he',hf⟩ := Diameter.splice_restrict (P.geometry.2 _ hn).1 hp.1
    hp.1.1 hc.1 ⟨le_rfl,hc.2.1,hc.2.2⟩
  have hs' := hs p.start hi
  have he'' := he'.trans (Diameter.splice_start (P.geometry.2 _ hn).1 hp.1).symm
  have hq' : path n (pre d.H) c (p.restrict p.first c) := ⟨hq.1,hp.2.1,rfl⟩
  obtain ⟨hchain,hdisp⟩ := Search.segment hn
    (show Span (pre d.H) (pre d.H) from ⟨(whole d).1,(whole d).1,le_rfl,
      (fullSpan d).2.2.1⟩)
    (show Span (pre d.H) c from ⟨(whole d).1,hc.1,hp.2.1.symm.trans_le hc.2.1,
      hc.2.2.trans (hp.2.2.trans_le (pre_le_post 0))⟩) hq'
  rw [he'',hf] at hdisp
  rw [he''] at hchain
  refine ⟨_,hs'.trans (by linarith),chain_short hchain ?_⟩
  have htri : |(p.site c:ℝ)| ≤ |(p.site c:ℝ)-p.start| + |(p.start:ℝ)| := by
    simpa using abs_add_le ((p.site c:ℝ)-p.start) p.start
  exact_mod_cast (show (m : ℝ) ≤ (p.restrict p.first c).steps.length by linarith)

lemma size_tail (A : UprightPaths.{u}) {d : Data} (hs : Starts d)
    {K J : Counts → ℝ} (hsz : ∀ n, good n → d.Sizes n (K n) (J n))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (h : Clocks P N) (hT : 1 ≤ (d.H:ℝ)) {y : ℝ} (hy : 0 ≤ y) :
    P.real {ω | 2000*(d.H:ℝ)+y < max (K (N ω)+J (N ω)) (d.portSize (N ω))} ≤
      2000 * Real.exp (-(1/32)*y) := by
  let T := d.H
  let M := 2000*(T:ℝ)+y
  let m := ⌊(M/2-T)/4⌋₊
  have hM : 2000 ≤ M := by dsimp [M]; linarith
  have hMT : 2000*(T:ℝ) ≤ M := by dsimp [M]; linarith
  have h0 : 0 ≤ (M/2-T)/4 := by linarith
  have hm1 : (m:ℝ) ≤ (M/2-T)/4 := Nat.floor_le h0
  have hm2 : (M/2-T)/4 < m+1 := Nat.lt_floor_add_one _
  have hm3 : M/16 ≤ m := by linarith
  have hm4 : 200*(T:ℝ) ≤ m := by linarith
  have hm5 : 1 ≤ m := by
    have : (1:ℝ) ≤ m := by linarith
    exact_mod_cast this

  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_measureReal]
  refine le_trans (measure_mono_ae (t := {ω | Long (N ω) T (M/2+5) m}) ?_)
    ((long_prob h (by linarith) hm5 hm4).trans (ENNReal.ofReal_le_ofReal ?_))
  · filter_upwards [(depth_and_good h).2] with ω hn hω
    change M < max _ _ at hω
    rcases lt_max_iff.mp hω with hω|hω
    · exact actualLong A hn hs (hsz _ hn) (by linarith) (by change 4*(m:ℝ) ≤ M/2-T; linarith) hω
    let l := uprightOffers d.list
    change M < Bar.reachVal (N ω) Bar.edgeMarks T T l + Bar.stepsVal (N ω) Bar.edgeMarks T T l at hω
    by_cases hr : Bar.reachVal (N ω) Bar.edgeMarks T T l ≤ M/2
    · exact portSteps (by linarith) hr (by linarith) (by linarith : M/2 < _)
    · obtain ⟨x,hx,hc⟩ := portReach (m := m) (l := l) (S := (T:ℝ))
        (by linarith : 0 ≤ M/2) (hs _ (.inl rfl)) (fun i => hs _ (.inr ⟨i,rfl⟩))
        (by linarith) (not_le.mp hr)
      exact ⟨x,hx.trans (by linarith),hc⟩
  have e1 : M/32 ≤ Real.exp (M/32) := (by linarith [Real.add_one_le_exp (M/32)])
  have e2 : Real.exp (-m) ≤ Real.exp (-(M/32)) * Real.exp (-(M/32)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have e3 : Real.exp (-(M/32)) ≤ Real.exp (-(1/32)*y) := Real.exp_le_exp.mpr (by linarith)
  have e4 : M/32 * Real.exp (-(M/32)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv]; exact (div_le_one (Real.exp_pos _)).mpr e1
  calc (2*(M/2+5)+1) * Real.exp (-m) ≤ (64*(M/32)) *
        (Real.exp (-(M/32)) * Real.exp (-(M/32))) :=
        mul_le_mul (by linarith) e2 (Real.exp_nonneg _) (by linarith)
    _ = 64*(M/32*Real.exp (-(M/32))) * Real.exp (-(M/32)) := by ring
    _ ≤ 64*1 * Real.exp (-(1/32)*y) := mul_le_mul (by linarith) e3 (Real.exp_nonneg _) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)



theorem sizeTails (A : UprightPaths.{u}) {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g) :
    SizeTails.{u} S := by
  intro C₀ c₀ hC _
  obtain ⟨r,hr,h⟩ := starts (c₀ := c₀) hs hC
  refine ⟨2000,1/32,r,by norm_num,by norm_num,hr,?_⟩
  intro d hn hd
  obtain ⟨K,J,hK,hJ,hv⟩ := sizeVersions A d
  exact ⟨K,J,hK,hJ,hv,fun _ _ _ _ _ hN _ hy =>
    size_tail A (h d hn hd) hv hN (hd.1.trans hd.2.1) hy⟩

end TetrominoDeposition.Sh.Upright.Cuts
