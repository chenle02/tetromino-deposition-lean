/-
Le Chen. Option scores at the cut agree above a threshold. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.WindowsCut

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Exchange.Windows

open Shells PriceSample

variable {X : Cell.AxisZ} {o : ZeroOption} {a b m n : Layer} {i j y : ℤ} {p q : History}
  {s s' : System} {V : WindowPair} {A : Bool → ℝ} {H L c t u e β : ℝ} {J : Bool}

/-! ### The option is seen at the cut only -/

lemma early_zero : p.Across X o (before t) (before 0) ↔ p.Across X none (before t) (before 0) := by
  have h (i : ℤ) (a b : Layer) (z : Option Cell.Tag) (hb : b ≤ before 0) :
      Required X o i a b z ↔ Required X none i a b z := by
    refine ⟨?_,fun h => .inl (by simpa [Required] using h)⟩
    rintro (h | ⟨e,-,-,rfl,-⟩ | ⟨e,-,-,rfl,-⟩)
    · exact .inl h
    · exact absurd hb zero_mid.not_ge
    · exact absurd hb zero_after.not_ge
  constructor
  · rintro ⟨hp,h1,h2⟩
    exact ⟨transfer hp (h1 ▸ layer_before _ _) (h2 ▸ layer_before _ _)
      fun a b z _ hb => h _ _ _ _ (h2 ▸ hb),h1,h2⟩
  · rintro ⟨hp,h1,h2⟩
    exact ⟨transfer hp (h1 ▸ layer_before _ _) (h2 ▸ layer_before _ _)
      fun a b z _ hb => (h _ _ _ _ (h2 ▸ hb)).symm,h1,h2⟩

lemma late_zero : p.Across X o (Shells.after 0) (before u) ↔
    p.Across X none (Shells.after 0) (before u) := by
  have h (i : ℤ) (a b : Layer) (z : Option Cell.Tag) (ha : Shells.after 0 ≤ a) :
      Required X o i a b z ↔ Required X none i a b z := by
    refine ⟨?_,fun h => .inl (by simpa [Required] using h)⟩
    rintro (h | ⟨e,-,rfl,-⟩ | ⟨e,-,rfl,-⟩)
    · exact .inl h
    · exact absurd ha zero_after.not_ge
    · exact absurd ha mid_after.not_ge
  have l0 (o : ZeroOption) : IsLayer o (Shells.after 0) := .inr (.inl rfl)
  constructor
  · rintro ⟨hp,h1,h2⟩
    exact ⟨transfer hp (h1 ▸ l0 _) (h2 ▸ layer_before _ _)
      fun a b z ha _ => h _ _ _ _ (h1 ▸ ha),h1,h2⟩
  · rintro ⟨hp,h1,h2⟩
    exact ⟨transfer hp (h1 ▸ l0 _) (h2 ▸ layer_before _ _)
      fun a b z ha _ => (h _ _ _ _ (h1 ▸ ha)).symm,h1,h2⟩

/-! ### Cutting and joining -/

lemma two_pieces (hp : p.Valid X o) (hm : p.On o m) :
    p.reward = (p.restrict p.first m).reward + (p.restrict m p.last).reward := by
  obtain ⟨cA,cB,cC⟩ := CuttingPlanarity.cutting X
  obtain ⟨a1,s1⟩ := cA p o hp _ _ hp.1 hm.1 ⟨le_rfl,hm.2.1,hm.2.2⟩
  obtain ⟨b1,-⟩ := cA p o hp _ _ hm.1 hp.2.1 ⟨hm.2.1,hm.2.2,le_rfl⟩
  have := (cC _ _ o a1.1 b1.1 rfl (s1 m ⟨hm.2.1,le_rfl⟩)).2.1
  rwa [cB p o hp m hm] at this

lemma three_pieces (hp : p.Valid X o) (hm : p.On o m) (hn : p.On o n) (h : m ≤ n) :
    p.reward = (p.restrict p.first m).reward + (p.restrict m n).reward +
      (p.restrict n p.last).reward := by
  obtain ⟨b1,-⟩ := (CuttingPlanarity.cutting X).1 p o hp _ _ hm.1 hp.2.1 ⟨hm.2.1,hm.2.2,le_rfl⟩
  have h2 := two_pieces b1.1 (m := n) ⟨hn.1,h,hn.2.2⟩
  change (p.restrict m p.last).reward = ((p.restrict m p.last).restrict m n).reward +
    ((p.restrict m p.last).restrict n p.last).reward at h2
  rw [restrict_twice hp hm.1 hp.2.1 hm.2.1 le_rfl h hn.2.2 le_rfl,
    restrict_twice hp hm.1 hp.2.1 hm.2.1 h hn.2.2 le_rfl le_rfl] at h2
  rw [two_pieces hp hm,h2,add_assoc]

lemma empty_history (h : p.steps = []) : p.finish = p.start ∧ p.reward = 0 := by
  simp [History.finish,History.site,History.word,History.reward,h,Cell.tracedSites]

/-- A continuation from the near side is one from the far side, with the same score. -/
lemma far_side (hu : 0 < u) (hp : Endpoints X none (before 0) (before u) i j p) :
    ∃ q, Endpoints X none (Shells.after 0) (before u) i j q ∧ q.reward = p.reward := by
  obtain ⟨hv,rfl,rfl⟩ := hp
  have ho : p.On none (Shells.after 0) :=
    ⟨.inr (.inl rfl),hv.2.1 ▸ zero_after.le,hv.2.2 ▸ after_before.mpr hu⟩
  have cA := (CuttingPlanarity.cutting X).1
  obtain ⟨a1,s1⟩ := cA p none hv.1 _ _ hv.1.1 ho.1 ⟨le_rfl,ho.2.1,ho.2.2⟩
  obtain ⟨a2,s2⟩ := cA p none hv.1 _ _ ho.1 hv.1.2.1 ⟨ho.2.1,ho.2.2,le_rfl⟩
  obtain ⟨e1,e2⟩ := empty_history (plain_steps (hv.2.1 ▸ a1))
  have e3 : p.site (Shells.after 0) = p.start := by
    rw [← s1 _ ⟨ho.2.1,le_rfl⟩]
    rw [hv.2.1]
    refine e1.trans ?_
    change p.site (before 0) = p.start
    rw [← hv.2.1]
    exact CuttingPlanarity.site_initial hv.1
  refine ⟨_,⟨hv.2.2 ▸ a2,e3,s2 _ ⟨ho.2.2,le_rfl⟩⟩,?_⟩
  have := two_pieces hv.1 ho
  rw [hv.2.1,e2,zero_add] at this
  exact this.symm

lemma near_side (hq : Endpoints X none (Shells.after 0) (before u) i j q) :
    ∃ p k, Endpoints X none (before 0) (before u) i k p ∧ p.reward = q.reward := by
  obtain ⟨hv,rfl,-⟩ := hq
  have h0 := rest_across X q.start
  obtain ⟨j1,j2,-,-⟩ := (CuttingPlanarity.cutting X).2.2 _ _ none h0.1 hv.1 hv.2.1.symm
    (empty_history rfl).1
  refine ⟨_,_,⟨⟨j1.1,j1.2.1,j1.2.2.trans hv.2.2⟩,rfl,rfl⟩,?_⟩
  rw [j2,(empty_history rfl).2,zero_add]

/-! ### The arrays of one system -/

/-- The free continuation from the cut. -/
def cont (s : System) (i : ℤ) : ℝ := WithBot.unbotD 0 (s.exit 0 i)

lemma exit_cont (hs : s.Admissible) (i : ℤ) : s.exit 0 i = (cont s i:WithBot ℝ) := by
  have h : s.exit 0 i ≠ ⊥ := by
    have := mABot_ne (b := s.bits) (hor := (s.rest-0).toNNReal)
      (l := single ⟨1,one_pos,fun _ => 0,fun _ => 0,i+s.cut.2⟩) hs.good
    rw [single_mABot] at this
    exact this
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp h
  rw [cont,← hv]; rfl

lemma rest_pos (hs : s.Admissible) : 0 < s.rest := sub_pos.mpr hs.time.2

/-- Every option path scores at most its arrival, its steps at the cut and the continuation. -/
lemma option_le (hs : s.Admissible) (hp : s.Runs o J p c) :
    ((c+p.reward:ℝ):WithBot ℝ) ≤ s.arrival 0 J (p.site (before 0)) +
      (((p.restrict (before 0) (Shells.after 0)).reward + cont s (p.site (Shells.after 0)):ℝ)
        :WithBot ℝ) := by
  obtain ⟨⟨hv,h1,h2⟩,ho⟩ := runs_iff.mp hp
  have hr := rest_pos hs
  have on1 : p.On o (before 0) :=
    ⟨layer_before _ _,h1 ▸ before_iff.mpr (by linarith [hs.time.1]),h2 ▸ before_iff.mpr hr.le⟩
  have on2 : p.On o (Shells.after 0) :=
    ⟨.inr (.inl rfl),on1.2.1.trans zero_after.le,h2 ▸ after_before.mpr hr⟩
  have cA := (CuttingPlanarity.cutting s.axis).1
  obtain ⟨a1,s1⟩ := cA p o hv _ _ hv.1 on1.1 ⟨le_rfl,on1.2.1,on1.2.2⟩
  obtain ⟨a3,s3⟩ := cA p o hv _ _ on2.1 hv.2.1 ⟨on2.2.1,on2.2.2,le_rfl⟩
  have k1 : ((c+(p.restrict p.first (before 0)).reward:ℝ):WithBot ℝ) ≤
      s.arrival 0 J (p.site (before 0)) := by
    refine le_arrival hs le_rfl hs.time.1.le ho ?_
    rw [neg_zero]
    exact ⟨early_zero.mp ⟨a1.1,a1.2.1.trans h1,a1.2.2⟩,CuttingPlanarity.site_initial hv,s1 _ ⟨on1.2.1,le_rfl⟩⟩
  obtain ⟨q,k,hq,he⟩ := near_side (X := s.axis) (u := s.rest) (i := p.site (Shells.after 0))
    (q := p.restrict (Shells.after 0) p.last) ⟨late_zero.mp ⟨a3.1,a3.2.1,a3.2.2.trans h2⟩,rfl,rfl⟩
  have k3 := le_exit hs (by linarith [hs.time.1]) hr.le hq
  rw [exit_cont hs,WithBot.coe_le_coe,he] at k3
  have hw := three_pieces hv on1 on2 zero_after.le
  have hle : c + p.reward ≤ (c+(p.restrict p.first (before 0)).reward) +
      ((p.restrict (before 0) (Shells.after 0)).reward + cont s (p.site (Shells.after 0))) := by
    rw [hw]; push_cast; linarith
  refine (WithBot.coe_le_coe.mpr hle).trans ?_
  rw [WithBot.coe_add]
  gcongr

/-- Prescribed steps at the cut extend to an option path with the best arrival and
the best continuation. -/
lemma option_build (hs : s.Admissible) (hq : q.Across s.axis o (before 0) (Shells.after 0))
    (he : s.arrival 0 J q.start = (e:WithBot ℝ)) :
    ∃ p c, s.Runs o J p c ∧ c + p.reward = e + q.reward + cont s q.finish ∧
      p.restrict (before 0) (Shells.after 0) = q := by
  have hr := rest_pos hs
  obtain ⟨i',c,q1,ho,hq1,e1⟩ := arrival_attained hs le_rfl hs.time.1.le
    (by rw [he]; exact WithBot.coe_ne_bot)
  rw [he,WithBot.coe_inj] at e1
  rw [neg_zero] at hq1
  obtain ⟨w1,w2,w3⟩ := hq1
  obtain ⟨j',q3,hq3,e3⟩ := exit_attained (i := q.finish) hs (by linarith [hs.time.1]) hr.le
    (by rw [exit_cont hs]; exact WithBot.coe_ne_bot)
  rw [exit_cont hs,WithBot.coe_inj] at e3
  obtain ⟨q4,⟨x1,x2,x3⟩,e4⟩ := far_side hr hq3
  replace w1 := early_zero (o := o).mpr w1
  replace x1 := late_zero (o := o).mpr x1
  obtain ⟨cA,-,cC⟩ := CuttingPlanarity.cutting s.axis
  obtain ⟨j1,j2,j3,j4⟩ := cC q1 q o w1.1 hq.1 (w1.2.2.trans hq.2.1.symm) w3
  have hf : (q1.join q).finish = q.finish := by
    have y1 := (cA _ o j1.1 q.first q.last hq.1.1 hq.1.2.1
      ⟨by rw [j1.2.1,w1.2.1,hq.2.1]; exact before_iff.mpr (by linarith [hs.time.1]),
        hq.1.2.2.1,le_rfl⟩).2 q.last ⟨hq.1.2.2.1,le_rfl⟩
    rw [j4] at y1
    exact y1.symm
  obtain ⟨z1,z2,z3,-⟩ := cC (q1.join q) q4 o j1.1 x1.1 (hq.2.2.trans x1.2.1.symm) (hf.trans x2.symm)
  refine ⟨_,c,runs_iff.mpr ⟨⟨z1.1,?_,?_⟩,?_⟩,?_,?_⟩
  · exact z1.2.1.trans (j1.2.1.trans w1.2.1)
  · exact z1.2.2.trans x1.2.2
  · have : ((q1.join q).join q4).start = i' := w2
    rw [this]; exact ho
  · rw [z2,j2,e1,e3,e4]; push_cast; ring
  · have hle : (q1.join q).first ≤ before 0 := by
      rw [j1.2.1,w1.2.1]; exact before_iff.mpr (by linarith [hs.time.1])
    have r := restrict_twice (k := (q1.join q).first) (m := before 0) (n := Shells.after 0)
      (l := Shells.after 0) z1.1 j1.1.1 (.inr (.inl rfl)) (le_of_eq z1.2.1) hle
      zero_after.le le_rfl (by rw [z1.2.2,x1.2.2]; exact after_before.mpr hr)
    rw [← r]
    have r1 : ((q1.join q).join q4).restrict (q1.join q).first (Shells.after 0) = q1.join q := by
      have := z3
      rwa [show (q1.join q).last = Shells.after 0 from hq.2.2] at this
    rw [r1]
    have := j4
    rwa [hq.2.1,hq.2.2] at this

/-- The normalized arrivals at the cut, with a price. -/
def level (s : System) (β : ℝ) (J : Bool) (i : ℤ) : WithBot ℝ :=
  s.arrival 0 J i + ((β - s.best J:ℝ):WithBot ℝ)

lemma level_le (h : Match s s' V L A H) (ht : -(5*L) ≤ t - β) (hs : Step i y e) :
    level s β J i + ((e + cont s y:ℝ):WithBot ℝ) ≤
      max (level s' β J i + ((e + cont s' y:ℝ):WithBot ℝ)) (t:WithBot ℝ) := by
  obtain ⟨o,ho,q,hq,rfl,rfl,rfl⟩ := step_path hs
  unfold level
  cases k : s.arrival 0 J q.start with
  | bot => simp
  | coe v =>
    rw [← WithBot.coe_add,← WithBot.coe_add]
    rcases le_or_gt (v+(β-s.best J)+(q.reward+cont s q.finish)) t with hv | hv
    · exact (WithBot.coe_le_coe.mpr hv).trans (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    obtain ⟨p,c,hp,he,hr⟩ := option_build h.good (hq _) k
    obtain ⟨p',c',hp',hle,hr'⟩ := h.normalized ho hp (by linarith)
    have hu := h.first.1
    have hw := h.second.1
    have l1 : before (-V.u) ≤ before 0 := before_iff.mpr (by linarith)
    have l2 : Shells.after 0 ≤ before V.w := after_before.mpr hw
    have hsame : p'.restrict (before 0) (Shells.after 0) = q := by
      obtain ⟨⟨v1,f1,g1⟩,-⟩ := runs_iff.mp hp
      obtain ⟨⟨v2,f2,g2⟩,-⟩ := runs_iff.mp hp'
      have b1 : p.first ≤ before (-V.u) := f1 ▸ before_iff.mpr (by linarith [h.first.2.1])
      have b2 : p'.first ≤ before (-V.u) := f2 ▸ before_iff.mpr (by linarith [h.first.2.2])
      have d1 : before V.w ≤ p.last := g1 ▸ before_iff.mpr h.second.2.1
      have d2 : before V.w ≤ p'.last := g2 ▸ before_iff.mpr h.second.2.2
      rw [← restrict_twice v2 (layer_before _ _) (layer_before _ _) b2 l1 zero_after.le l2 d2,hr',
        restrict_twice v1 (layer_before _ _) (layer_before _ _) b1 l1 zero_after.le l2 d1,hr]
    have hz := option_le h.good' hp'
    have e1 : p'.site (before 0) = q.start := congrArg History.start hsame
    have e2 : p'.site (Shells.after 0) = q.finish := by
      obtain ⟨⟨v2,f2,g2⟩,-⟩ := runs_iff.mp hp'
      have := ((CuttingPlanarity.cutting s'.axis).1 p' o v2 (before 0) (Shells.after 0)
        (layer_before _ _) (.inr (.inl rfl))
        ⟨f2 ▸ before_iff.mpr (by linarith [h.good'.time.1]),zero_after.le,
          g2 ▸ after_before.mpr (rest_pos h.good')⟩).2 (Shells.after 0) ⟨zero_after.le,le_rfl⟩
      rw [hsame] at this
      rw [← this,History.finish,(hq s'.axis).2.2]
    rw [hsame,e1,e2] at hz
    cases k' : s'.arrival 0 J q.start with
    | bot => rw [k'] at hz; exact absurd hz (by simp)
    | coe v' =>
      rw [k',← WithBot.coe_add,WithBot.coe_le_coe] at hz
      rw [← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe]
      linarith

/-- The two systems have the same normalized option scores above t. -/
theorem level_near (h : Match s s' V L A H) (ht : -(5*L) ≤ t - β) (J : Bool) :
    Near t (level s β J) (level s' β J) (cont s) (cont s') := fun _ _ _ hs =>
  le_antisymm (max_le (level_le h ht hs) (le_max_right _ _))
    (max_le (level_le h.symm ht hs) (le_max_right _ _))

end TetrominoDeposition.Exchange.Windows
