/-
Le Chen. Proof of L:mix-cuts: a counted pair of the sticky family lies in
a measurable event on the clocks, and the crude bound for the number of pairs. The cells have
the physical length 1/α, and the caps for the slack and for the distance differ. This is the
argument of `Exchange.CutsCounted` and `Exchange.CutsRead`, where both caps are the same and
cells have length one. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NearCuts.Room
public import TetrominoDeposition.Exchange.CutsSum

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Classical

namespace TetrominoDeposition.Mix.NearCuts

open Ages (Diagram)
open Shells Shells.Count Exchange Exchange.PriceSample Exchange.Early Exchange.Sizes
open Exchange.Moments
open Cell (AxisZ)
open Graphical (Counts Time test_exists)

variable {n : Counts} {b : Cell.Bits} {u : Cell.RecordZ} {hor : Time} {l : Ordered.Offers}
  {X : AxisZ} {σ ℓ c₀ : ℝ} {i x : ℤ}

/-- Two near maximal paths, disjoint so far and both near x, at some rational time in [a,b). -/
def MetIn (N β ℓ a b : ℝ) (x : ℤ) (L : Lists) (X : AxisZ) : Prop :=
  ∃ t : ℚ, ((t:ℝ) ∈ Ico a b ∧ (t:ℝ) ≤ N) ∧ MetAt N β ℓ t x L X

/-- Read by a measurable set on regular clocks. -/
lemma metIn_reads (N β ℓ a b : ℝ) (x : ℤ) (L : Lists) : ∃ H : Set AxisZ, MeasurableSet H ∧
    ∀ X, RegularAxis X → (X ∈ H ↔ MetIn N β ℓ a b x L X) := by
  let H (t : ℚ) : Set (AxisZ × PUnit.{1}) :=
    pairSet N t β (Lists.read.{0} L) (narrowSet N 0 1 ℓ ((t:ℝ),(x:ℝ)))
  have hH (t : ℚ) : MeasurableSet (H t) :=
    pairSet_meas (Lists.read_meas.{0} L) _ _ _ fun k => narrowSet_meas N 0 1 ℓ _ k
  refine ⟨{X | ∃ t : ℚ, ((t:ℝ) ∈ Ico a b ∧ (t:ℝ) ≤ N) ∧ (X,PUnit.unit.{1}) ∈ H t},
    test_exists fun t => (MeasurableSet.const _).inter
      ((hH t).preimage (measurable_id.prodMk measurable_const)),fun X hX => ?_⟩
  refine exists_congr fun t => and_congr_right fun _ => ?_
  exact pairSet_iff (w := (X,PUnit.unit.{1})) (P := fun _ => Narrow 0 1 ℓ ((t:ℝ),(x:ℝ))) hX
    fun _ hi => narrowSet_iff hX hi

/-- A counted pair is a pair of near maximal paths which are close, on the clocks seen from
the top. -/
theorem counted_in (hn : Graphical.good n) (hX : Rel (hor:ℝ) 0 (axis u n b) X)
    (hq : ∀ r : ℚ, ∀ k, ¬ Launch (axis u n b) (-(hor-r)) k)
    (hc : countedAtP n b hor hor σ ℓ c₀ l i x) :
    MetIn hor σ ℓ (c₀*i) (c₀*(i+1)) x (lists l) X := by
  obtain ⟨t,h1,h2,h3,h4,k,p,q,x',hp,hq',hk,hj,hx,hx',hd,hap,hA,hJ⟩ := hc
  change |(x:ℝ)-x'| ≤ ℓ at hd
  have hℓ : 0 ≤ ℓ := (abs_nonneg _).trans hd
  have cp := counted_path (x := x) (β := σ) hX hp h3 h4 (hq t) (ℓ := ℓ)
    (by rw [hx,sub_self,abs_zero]; exact hℓ) (contender_past (u := u) hn hp hk hA)
  have cq := counted_path (x := x) (β := σ) (l := single l) hX hq' h3 h4 (hq t) (ℓ := ℓ)
    (by rw [hx',abs_sub_comm]; exact hd)
    (contender_past (u := u) (l := single l) (k := (0 : Fin 1)) hn hq' hj.symm
      (by rw [single_mAVal]; change _ - (0+(q.reward:ℝ)) ≤ _; rw [zero_add]; exact hJ))
  refine ⟨t,⟨⟨h1,h2⟩,h4.le⟩,fun j => carry hor 0 (endAt (Shells.after 0) (bif j then q else p)),
    fun c hct hm => ?_,?_⟩
  · obtain ⟨m1,m2,m3⟩ := hm
    obtain ⟨c',o1,rfl⟩ := carry_of_on m1
    obtain ⟨c'',o2,he⟩ := carry_of_on m2
    obtain rfl := moveLayer_inj.mp he
    rw [carry_site,carry_site,sub_zero,sub_zero] at m3
    have hct' : time c'' ≤ -(hor-t) := by
      have : time c'' + hor ≤ t := hct
      linarith
    have sp := slab_layers.mp (slab_mem (u := u) hp)
    have sq := slab_layers.mp (slab_mem (u := u) hq')
    have rp := past_restrict hp h3 h4
    have rq := past_restrict hq' h3 h4
    have key (e : Layer) (le : IsLayer none e)
        (he : e ∈ Icc (Shells.before (-(hor:ℝ))) (Shells.before (-(hor-t))))
        (hs : p.site e = q.site e) : False := by
      refine hap e ⟨⟨le,?_⟩,⟨le,?_⟩,?_⟩
      · exact he
      · exact he
      · rw [rp.2 e he,rq.2 e he]
        exact hs
    have ho : Shells.before (-(hor:ℝ)) ≤ c'' := o1.2.1.trans' hp.2.1.symm.le
    rcases le_or_gt c'' (Shells.before (-(hor-t))) with h | h
    · exact key c'' o1.1 ⟨ho,h⟩ m3
    · have h5 : time c'' = -(hor-t) := le_antisymm hct' (Interior.time_mono h.le)
      have w1 : Shells.before (-(hor:ℝ)) ≤ Shells.before (-(hor-t)) := before_mono (by linarith)
      have w2 : Shells.after (-(hor-t)) ≤ Shells.after 0 :=
        Prod.Lex.le_iff.mpr (.inl (by change -((hor:ℝ)-t) < 0; linarith))
      have e1 := site_cut sp.1 (hq t) (sp.2.1 ▸ w1) (sp.2.2 ▸ w2) o1.1 h5
      have e2 := site_cut sq.1 (hq t) (sq.2.1 ▸ w1) (sq.2.2 ▸ w2) o1.1 h5
      exact key _ (.inl rfl) ⟨w1,le_rfl⟩ (e1.symm.trans (m3.trans e2))
  · rintro (_ | _)
    exacts [cp,cq]

theorem site_reached (hn : Graphical.good n) (hc : countedAtP n b hor hor σ ℓ c₀ l i x) :
    |(x:ℝ)| ≤ reachVal n b hor hor l := by
  obtain ⟨t,-,-,h3,h4,k,p,-,-,hp,-,hk,-,hx,-⟩ := hc
  refine le_csSup (reach_bdd hn) ⟨t,x,l.site k,h3.le,h4.le,.inr ⟨k,rfl⟩,?_,rfl⟩
  have hr := past_restrict hp h3 h4
  have h5 : ((Real.toNNReal (hor-t)):ℝ) = hor-t := Real.coe_toNNReal _ (by linarith)
  have hle : Real.toNNReal ((hor:ℝ)-t) ≤ hor := by
    rw [← NNReal.coe_le_coe,h5]; linarith
  have he : Endpoints (pastAxis n b) none (Shells.before (-(hor:ℝ)))
      (Shells.before (-((Real.toNNReal ((hor:ℝ)-t)):ℝ))) (l.site k) x
      (p.restrict (Shells.before (-(hor:ℝ))) (Shells.before (-(hor-t)))) := by
    rw [h5]
    exact ⟨hr.1,(site_top hp).trans hk.symm,
      (hr.2 _ ⟨before_mono (by linarith),le_rfl⟩).trans hx⟩
  have h6 := reward_le_pval hn hle he
  intro h0
  rw [pval,h0] at h6
  exact absurd (le_bot_iff.mp h6) WithBot.coe_ne_bot

/-- The cell of a counted pair. -/
lemma cell_time (hc₀ : 0 < c₀) (hc : countedAtP n b hor hor σ ℓ c₀ l i x) :
    0 ≤ i ∧ c₀*i ≤ hor := by
  obtain ⟨t,h1,h2,h3,h4,-⟩ := hc
  constructor
  · have : 0 < c₀*((i:ℝ)+1) := h3.trans h2
    have : (0:ℝ) < i+1 := pos_of_mul_pos_right this hc₀.le
    have : (0:ℤ) < i+1 := by exact_mod_cast this
    omega
  · linarith

/-- The crude bound of the number of pairs. T is the horizon in sticky units. -/
lemma count_le (hn : Graphical.good n) (hc₀ : 0 < c₀) {T R : ℝ} (hT : 1 ≤ T) (hTR : T ≤ R)
    (h : hor = c₀*T) (hr : reachVal n b hor hor l ≤ 31*R) :
    Measure.count {q : ℤ × ℤ | countedAtP n b hor hor σ ℓ c₀ l q.1 q.2} ≤
      ENNReal.ofReal (200*R^4) := by
  have hs : {q : ℤ × ℤ | countedAtP n b hor hor σ ℓ c₀ l q.1 q.2} ⊆ ↑(pairBox 0 T (31*R)) := by
    intro q hq
    have h2 := cell_time hc₀ hq
    rw [h] at h2
    exact mem_pairBox.mpr ⟨⟨by exact_mod_cast h2.1,le_of_mul_le_mul_left h2.2 hc₀⟩,
      (site_reached hn hq).trans hr⟩
  refine (measure_mono hs).trans ?_
  rw [Measure.count_apply_finset,← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal
    ((pairBox_card le_rfl (by linarith) (by linarith)).trans ?_)
  have hR : 1 ≤ R := hT.trans hTR
  have h2 : R^2 ≤ R^4 := pow_le_pow_right₀ hR (by norm_num)
  calc (T+1)*(2*(31*R)+1) ≤ (2*R)*(63*R) := by gcongr <;> linarith
    _ = 126*R^2 := by ring
    _ ≤ _ := by nlinarith [sq_nonneg R]

end TetrominoDeposition.Mix.NearCuts
