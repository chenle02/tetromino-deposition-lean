/-
Le Chen. Second output. No counted encounter at early cuts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.CutsSizes
public import TetrominoDeposition.Exchange.CutsScales
public import TetrominoDeposition.Exchange.CommonSlab
public import TetrominoDeposition.Shells.Diameter.Intervals

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange.Early

open Shells PriceSample
open Shells.Variables (Scales)
open Graphical (Counts good Time Clocks)

variable {X Y : Cell.AxisZ} {n : Counts} {b : Cell.Bits} {u : Cell.RecordZ} {hor : Time}
  {p q : History} {l : Ordered.Offers} {a : Layer} {β : ℝ}

/-- The two-sided axis with the clocks of the price family as its past. -/
abbrev axis (u : Cell.RecordZ) (n : Counts) (b : Cell.Bits) : Cell.AxisZ :=
  (u,Cell.storeField (Cell.fieldOf n b))

lemma before_mono {s t : ℝ} (h : s ≤ t) : before s ≤ before t := by
  rw [before,before,Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact .inl h
  · exact .inr ⟨h,le_rfl⟩

lemma move_zero : movePath 0 p = p := by
  have h : moveStep 0 = id := by
    funext d
    simp [moveStep,moveLayer]
  simp [movePath,moveLayer,h]

lemma across_congr (h : ∀ t : ℝ, t ≤ 0 → ∀ i e, Launch Y t (i,e) ↔ Launch X t (i,e))
    (hp : p.Across X none a (after 0)) : p.Across Y none a (after 0) := by
  have := movePath_across (s := 0) (Y := Y) hp fun t i e _ ht => by
    rw [after,after,Prod.Lex.toLex_le_toLex] at ht
    rw [add_zero]
    exact h t (by rcases ht with h | h; exacts [le_of_lt h,h.1.le]) i e
  rw [move_zero,moveLayer_after] at this
  simpa [moveLayer] using this

lemma past_eq (t : ℝ) (ht : t ≤ 0) (i : ℤ) (e : Bool) :
    Launch (axis u n b) t (i,e) ↔ Launch (pastAxis n b) t (i,e) := by
  simp only [Launch,ite_eq_right ht.not_gt]
  rfl

lemma slab_iff : Diameter.slab (-(hor:ℝ)) hor (axis u n b) q ↔
    q.Across (pastAxis n b) none (before (-(hor:ℝ))) (after 0) := by
  rw [Diameter.slab,neg_add_cancel]
  exact ⟨across_congr fun t ht i e => (past_eq t ht i e).symm,across_congr past_eq⟩

lemma slab_mem (hp : Whole n b hor p) :
    Diameter.slab (-(hor:ℝ)) hor (axis u n b) (endAt (after 0) p) :=
  slab_iff.mpr (extend_end hp)

lemma slab_of (hq : Diameter.slab (-(hor:ℝ)) hor (axis u n b) q) :
    ∃ p, Whole n b hor p ∧ q = endAt (after 0) p := by
  have h := slab_iff.mp hq
  refine ⟨endAt (before 0) q,shrink_end ?_ h,?_⟩
  · rw [before,before,Prod.Lex.toLex_le_toLex]
    rcases (neg_nonpos.mpr hor.coe_nonneg).lt_or_eq with h | h
    · exact .inl h
    · exact .inr ⟨h,le_rfl⟩
  · obtain ⟨-,-,hl⟩ := h
    simp only [endAt]
    rw [← hl]

lemma scores_past {v : ℝ} : Scores (Diameter.slab (-(hor:ℝ)) hor (axis u n b))
    (Free l.site l.offer) (endAt (after 0) p) v ↔
      Diameter.slab (-(hor:ℝ)) hor (axis u n b) (endAt (after 0) p) ∧
      ∃ k, l.site k = p.start ∧ v = l.offer k + p.reward := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨r,⟨r1,r2,⟨k,hk,rfl⟩,hu,rfl⟩,rfl⟩
    have : r2 = 0 := (WithBot.coe_injective hu).symm
    exact ⟨k,hk,by rw [this,add_zero]; rfl⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨l.offer k,⟨l.offer k,0,⟨k,hk,rfl⟩,rfl,(add_zero _).symm⟩,rfl⟩

/-- A path of small slack in the family is a contender on the two-sided axis. -/
lemma contender_past (hn : good n) (hp : Whole n b hor p)
    {k : Fin l.size} (hk : l.site k = p.start)
    (hs : mAVal n b hor l - (l.offer k + p.reward) ≤ β) :
    Contender (Diameter.slab (-(hor:ℝ)) hor (axis u n b)) (Free l.site l.offer) β
      (endAt (after 0) p) := by
  have hb : mABot n b hor l ≠ ⊥ := fun e => by
    have := le_mABot hn hp hk
    rw [e] at this
    exact absurd (le_bot_iff.mp this) WithBot.coe_ne_bot
  have he : mABot n b hor l = ((mAVal n b hor l:ℝ):WithBot ℝ) := by
    obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp hb
    rw [mAVal,← hv]
    rfl
  have hm : Maximum (Diameter.slab (-(hor:ℝ)) hor (axis u n b)) (Free l.site l.offer)
      ((mAVal n b hor l:ℝ):WithBot ℝ) := by
    obtain ⟨j,q,hq,hj,hv⟩ := mABot_attained hn hb
    refine .inr ⟨_,⟨⟨_,scores_past.mpr ⟨slab_mem hq,j,hj,rfl⟩⟩,?_⟩,he ▸ hv⟩
    rintro v ⟨q',hq'⟩
    obtain ⟨q',hw,rfl⟩ := slab_of hq'.1
    obtain ⟨-,i,hi,rfl⟩ := scores_past.mp hq'
    exact WithBot.coe_le_coe.mp ((le_mABot hn hw hi).trans hv.le)
  exact ⟨_,⟨mAVal n b hor l,_,hm,scores_past.mpr ⟨slab_mem hp,k,hk,rfl⟩,rfl⟩,hs⟩

lemma site_top (hp : Whole n b hor p) : p.site (before (-(hor:ℝ))) = p.start := by
  obtain ⟨hv,hf,-⟩ := hp
  have h := (CuttingPlanarity.cutting (pastAxis n b)).2.1 p none hv p.first
    ⟨hv.1,le_rfl,hv.2.2.1⟩
  exact hf ▸ congrArg History.start h

/-- The range of a path over the first s units of book time. -/
lemma range_top {S : Scales} {v s L t : ℝ} (hp : Whole n b hor p) (hs : s ≤ hor)
    (h : Diameter.RangeCost S v s L (endAt (after 0) p)) (ht0 : 0 ≤ t) (ht : t ≤ s) :
    |(p.start:ℝ) - p.site (before (-((hor:ℝ)-t)))| ≤ L*S.W s := by
  have hp' := extend_end hp
  have l1 : before (-(hor:ℝ)) ≤ before (-((hor:ℝ)-t)) := before_mono (by linarith)
  have l2 : before (-((hor:ℝ)-t)) ≤ before (-(hor:ℝ)+s) := before_mono (by linarith)
  have l3 : before (-(hor:ℝ)+s) ≤ after 0 := (before_mono (by linarith)).trans
    (by rw [before,after,Prod.Lex.toLex_le_toLex]; simp : before (0:ℝ) ≤ after 0)
  have on (c : ℝ) (h1 : before (-(hor:ℝ)) ≤ before c) (h2 : before c ≤ after 0) :
      (endAt (after 0) p).On none (before c) :=
    ⟨.inl rfl,by rw [hp'.2.1]; exact h1,by rw [hp'.2.2]; exact h2⟩
  have h1 := h _ _ (on _ le_rfl (l1.trans (l2.trans l3))) (on _ (l1.trans l2) l3) (l1.trans l2)
  have ed : time (before (-(hor:ℝ)+s)) - time (before (-(hor:ℝ))) = s := by
    change (-(hor:ℝ)+s) - -(hor:ℝ) = s; ring
  simp only [ed] at h1
  have h2 := (h1 le_rfl).2 _ _ (on _ le_rfl (l1.trans (l2.trans l3)))
    (on _ l1 (l2.trans l3)) ⟨le_rfl,l1.trans l2⟩ ⟨l1,l2⟩
  rw [← site_top hp]
  exact h2

/-- Two paths of small range cannot be close at an early cut. -/
lemma no_early {S : Scales} {v s L D : ℝ} (hn : good n) {i x : ℤ}
    (hc : countedAt n b hor hor l D i x) (hs : s ≤ hor) (hi : (i:ℝ)+1 ≤ s)
    (hB : Real.log (2+hor)^D ≤ S.B s)
    (hw : 2*(L*S.W s) + Real.log (2+hor)^D < (l.j:ℝ) - l.site ⟨0,l.nonempty⟩ ∧
      ∀ k, 2*(L*S.W s) + Real.log (2+hor)^D < (l.j:ℝ) - l.site k) :
    (∃ p, Contender (Diameter.slab (-(hor:ℝ)) hor (axis u n b)) (Free l.site l.offer) (S.B s) p ∧
      ¬ Diameter.RangeCost S v s L p) ∨
    ∃ p, Contender (Diameter.slab (-(hor:ℝ)) hor (axis u n b))
      (Free (single l).site (single l).offer) (S.B s) p ∧ ¬ Diameter.RangeCost S v s L p := by
  obtain ⟨tQ,h1,h2,h3,h4,k,p,q,x',hp,hq,hk,hj,hx,hx',hd,-,hA,hJ⟩ := hc
  by_contra hno
  push Not at hno
  have rp := hno.1 _ (contender_past hn hp hk (hA.trans hB))
  have rq := hno.2 _ (contender_past (l := single l) (k := (0 : Fin 1)) hn hq hj.symm
    (by rw [single_mAVal]; change _ - (0+(q.reward:ℝ)) ≤ _; rw [zero_add]; exact hJ.trans hB))
  have hts : (tQ:ℝ) ≤ s := by linarith
  have bp := range_top hp hs rp h3.le hts
  have bq := range_top hq hs rq h3.le hts
  rw [hx,← hk] at bp
  rw [hx',hj] at bq
  have hw' := hw.2 k
  change |(x:ℝ)-x'| ≤ Real.log (2+hor)^D at hd
  rw [abs_le] at bp bq hd
  linarith [bp.1,bp.2,bq.1,bq.2,hd.1,hd.2]

/-- X03, second output, for the physical family. -/
theorem earlyCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Cell.Bits} (α : ℝ) {S : Scales} {v : ℝ → ℝ} (hS : S.Physical v)
    (hO : Diameter.Ordinary (P.prod P)
      (Prod.map (Cell.stored N B) (Cell.stored N B)) S (v 0))
    {ζ g η : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1/2) (hη : 0 < η) (ha : η ≤ S.a) (hb : η ≤ 1-2*S.b)
    (hg : g ≤ η/4) {good : Set Ω} (hG : GoodSet P N B ζ good) :
    (priceFamily N B α (fun n => S.W n) ζ g good).EarlyCount P η := by
  intro D ε J _ hε hgε hJ
  change g ≤ η*ε/2 at hgε
  obtain ⟨C,k,m,hC,hE⟩ := hO 1 le_rfl
  let e := min ε (1/2)
  have he : 0 < e := lt_min hε (by norm_num)
  have hge : g ≤ η*e/2 := by
    rcases min_choice ε (1/2) with h | h
    · rw [show e = ε from h]; exact hgε
    · rw [show e = 1/2 from h]; linarith
  refine ⟨2*C,by linarith,?_⟩
  filter_upwards [ready hS hζ hζ' hη ha he (min_le_right _ _) hge hC D J hJ k m,
    list_width hS hη hb hg,eventually_ge_atTop 1,
    ((tendsto_rpow_atTop hζ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with n hR hw hn1 hz l hl
  have hn : (1:ℝ) ≤ n := by exact_mod_cast hn1
  let T : Time := ((n:ℝ)^(1+ζ)).toNNReal
  have hT : (T:ℝ) = (n:ℝ)^(1+ζ) := Real.coe_toNNReal _ (by positivity)
  have h2n : 2*(n:ℝ) ≤ T := by
    rw [hT,Real.rpow_add (by linarith),Real.rpow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left hz (by linarith)
  obtain ⟨hj,hs⟩ := list_sites (n := n) (W := S.W n) (g := g) hl
  set s := 2*(n:ℝ)^(1-e) with hsd
  set L := C*level ζ e n^k with hLd
  have hW1 : 1 ≤ S.W T := by rw [hT]; exact hR.width
  have fit {z : ℤ} (hz : |(z:ℝ)| ≤ 2*(4*(n:ℝ)^g*S.W n)) : |(z:ℝ)| ≤ (1+(T:ℝ))*S.W T := by
    have hT0 : 0 ≤ (T:ℝ) := T.2
    nlinarith
  let Bad (l' : Ordered.Offers) : Set (Ω × Ω) := {w | ∃ p : History,
    Contender (Diameter.slab (-(T:ℝ)) T (Prod.map (Cell.stored N B) (Cell.stored N B) w))
      (Free l'.site l'.offer) (S.B s) p ∧ ¬ Diameter.RangeCost S (v 0) s L p}
  have bad (l' : Ordered.Offers) (hf : ∀ i, |(l'.site i:ℝ)| ≤ (1+(T:ℝ))*S.W T) :
      (P.prod P) (Bad l') ≤ ENNReal.ofReal (C*(n:ℝ)^(-J)) := by
    have h := hE (-(T:ℝ)) T s (1+T) (lg ζ n^2) hR.start (by rw [hT]; exact hR.fits)
      (by linarith [T.2]) (one_le_pow₀ hR.one) (by rw [hT]; exact hR.long) l'.size
      (.free l'.site) hf l'.offer
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((le_trans (le_of_eq ?_) h).trans
      (mul_le_mul_of_nonneg_left hR.rare (by linarith)))
    simp only [Bad,hLd,level,lg,hsd,hT]
    rfl
  have hsub : (univ : Set Ω) ×ˢ {ω | ∃ q : ℤ × ℤ,
      (q,ω) ∈ ((priceFamily N B α (fun n => S.W n) ζ g good).sample n l).counted D ∧
        (q.1:ℝ) ≤ (n:ℝ)^(1-ε)} ⊆ Bad l ∪ Bad (single l) := by
    rintro ⟨ω',ω⟩ ⟨-,⟨i,x⟩,⟨hgood,hc⟩,hi⟩
    have hc' : countedAt (N ω) (B ω) T T l D i x := by rw [hT]; exact hc
    have hi' : (i:ℝ)+1 ≤ s := by
      have h1 : (n:ℝ)^(1-ε) ≤ (n:ℝ)^(1-e) :=
        Real.rpow_le_rpow_of_exponent_le hn (by linarith [min_le_left ε (1/2)])
      have h2 : 1 ≤ (n:ℝ)^(1-e) := Real.one_le_rpow hn (by linarith [min_le_right ε (1/2)])
      change (i:ℝ) ≤ _ at hi
      linarith
    have gap (k : Fin l.size) : 2*(L*S.W s) + Real.log (2+T)^D < (l.j:ℝ)-l.site k := by
      rw [hT]
      exact hR.early.trans_le (hl.2 k).2.1
    exact no_early (u := Cell.stored N B ω') (v := v 0) (L := L) (hG.2.2.1 ω hgood) hc'
      (by rw [hT]; exact hR.fits) hi' (by rw [hT]; exact hR.slack) ⟨gap _,gap⟩
  calc _ = (P.prod P) ((univ : Set Ω) ×ˢ _) := by rw [Measure.prod_prod,measure_univ,one_mul]
    _ ≤ (P.prod P) (Bad l) + (P.prod P) (Bad (single l)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (C*(n:ℝ)^(-J)) + ENNReal.ofReal (C*(n:ℝ)^(-J)) :=
        add_le_add (bad l fun i => fit (hs i)) (bad (single l) fun _ => fit hj)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end TetrominoDeposition.Exchange.Early
