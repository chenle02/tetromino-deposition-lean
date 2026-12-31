/-
Le Chen. A path near the optimum of one system has a partner in the other. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.WindowsReads

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Exchange.Windows

open Shells PriceSample

variable {X Y : Cell.AxisZ} {o o' : ZeroOption} {p q : History} {a b : Layer} {i j : ℤ}
  {t u w c L : ℝ} {J : Bool} {s s' : System} {V : WindowPair}

/-- Validity reads the axis and the option along the path only. -/
lemma transfer (hp : p.Valid X o) (h1 : IsLayer o' p.first) (h2 : IsLayer o' p.last)
    (h : ∀ a b z, p.first ≤ a → b ≤ p.last →
      (Required X o (p.site a) a b z ↔ Required Y o' (p.site a) a b z)) : p.Valid Y o' := by
  obtain ⟨-,-,h3,h4,h5,h6⟩ := hp
  refine ⟨h1,h2,h3,h4,fun d hd => ?_,fun a b z ha hb hr => h6 a b z ha hb ((h a b z ha hb).mpr hr)⟩
  obtain ⟨k1,k2,a,ha,hr⟩ := h5 d hd
  exact ⟨k1,k2,a,ha,(h a _ _ ha k2).mp hr⟩

lemma layer_before (o : ZeroOption) (t : ℝ) : IsLayer o (before t) := .inl rfl

lemma layer_some (o : ZeroOption) {a : Layer} (h : IsLayer none a) : IsLayer o a := by
  rcases h with h | h | h
  exacts [.inl h,.inr (.inl h),absurd rfl h.1]

lemma between_not_le (ht : t < 0) : ¬ between ≤ before t := by
  rw [between,before,Prod.Lex.toLex_le_toLex]
  simp [ht.not_gt,ht.ne']

lemma not_le_between (ht : 0 < t) : ¬ before t ≤ between := by
  rw [between,before,Prod.Lex.toLex_le_toLex]
  simp [ht.not_gt,ht.ne']

/-- Before the cut the option is not seen. -/
lemma required_early (ht : t < 0) (hb : b ≤ before t) {z : Option Cell.Tag} :
    Required X o i a b z ↔ Required X none i a b z := by
  refine ⟨?_,fun h => .inl (by simpa [Required] using h)⟩
  rintro (h | ⟨e,-,-,rfl,-⟩ | ⟨e,-,-,rfl,-⟩)
  · exact .inl h
  · exact absurd hb (between_not_le ht)
  · exact absurd (after_before.mp hb) ht.not_gt

/-- After the cut the option is not seen. -/
lemma required_late (ht : 0 < t) (ha : before t ≤ a) {z : Option Cell.Tag} :
    Required X o i a b z ↔ Required X none i a b z := by
  refine ⟨?_,fun h => .inl (by simpa [Required] using h)⟩
  rintro (h | ⟨e,-,rfl,-⟩ | ⟨e,-,rfl,-⟩)
  · exact .inl h
  · exact absurd (before_iff.mp ha) ht.not_ge
  · exact absurd ha (not_le_between ht)

lemma early_iff (hu : u < 0) : p.Across X o (before t) (before u) ↔
    p.Across X none (before t) (before u) := by
  constructor
  · rintro ⟨h,h1,h2⟩
    refine ⟨transfer h (h1 ▸ layer_before _ _) (h2 ▸ layer_before _ _) ?_,h1,h2⟩
    exact fun a b z _ hb => required_early hu (h2 ▸ hb)
  · rintro ⟨h,h1,h2⟩
    refine ⟨transfer h (h1 ▸ layer_before _ _) (h2 ▸ layer_before _ _) ?_,h1,h2⟩
    exact fun a b z _ hb => (required_early hu (h2 ▸ hb)).symm

lemma late_iff (ht : 0 < t) : p.Across X o (before t) (before u) ↔
    p.Across X none (before t) (before u) := by
  constructor
  · rintro ⟨h,h1,h2⟩
    refine ⟨transfer h (h1 ▸ layer_before _ _) (h2 ▸ layer_before _ _) ?_,h1,h2⟩
    exact fun a b z ha _ => required_late ht (h1 ▸ ha)
  · rintro ⟨h,h1,h2⟩
    refine ⟨transfer h (h1 ▸ layer_before _ _) (h2 ▸ layer_before _ _) ?_,h1,h2⟩
    exact fun a b z ha _ => (required_late ht (h1 ▸ ha)).symm

/-- The option that does nothing leaves the ordinary paths. -/
lemma idle_iff : p.Across X (some (none,false)) (before t) (before u) ↔
    p.Across X none (before t) (before u) := by
  have h (i : ℤ) (a b : Layer) (z : Option Cell.Tag) :
      Required X (some (none,false)) i a b z ↔ Required X none i a b z := by simp [Required]
  constructor
  · rintro ⟨hp,h1,h2⟩
    exact ⟨transfer hp (h1 ▸ layer_before _ _) (h2 ▸ layer_before _ _)
      fun _ _ _ _ _ => h _ _ _ _,h1,h2⟩
  · rintro ⟨hp,h1,h2⟩
    exact ⟨transfer hp (h1 ▸ layer_before _ _) (h2 ▸ layer_before _ _)
      fun _ _ _ _ _ => (h _ _ _ _).symm,h1,h2⟩

/-- A restriction of a restriction. -/
lemma restrict_twice {k m n l : Layer} (hp : p.Valid X o) (hk : IsLayer o k) (hl : IsLayer o l)
    (h1 : p.first ≤ k) (h2 : k ≤ m) (h3 : m ≤ n) (h4 : n ≤ l) (h5 : l ≤ p.last) :
    (p.restrict k l).restrict m n = p.restrict m n := by
  have hs := ((CuttingPlanarity.cutting X).1 p o hp k l hk hl ⟨h1,h2.trans (h3.trans h4),h5⟩).2 m
    ⟨h2,h3.trans h4⟩
  change History.mk m n ((p.restrict k l).site m) _ = History.mk m n (p.site m) _
  rw [hs]
  congr 1
  simp only [History.restrict,List.filter_filter]
  refine List.filter_congr fun d _ => ?_
  by_cases k1 : m < d.post <;> by_cases k2 : d.post ≤ n <;> simp [k1,k2]
  exact ⟨h2.trans_lt k1,k2.trans h4⟩

/-- The hypotheses of L:tt-windows for a pair of systems, in one direction. The
entry constants are A true and A false, the exit constant is H. -/
structure Match (s s' : System) (V : WindowPair) (L : ℝ) (A : Bool → ℝ) (H : ℝ) : Prop where
  good : s.Admissible
  good' : s'.Admissible
  pos : 0 < L
  first : 0 < V.u ∧ V.u ≤ s.cut.1 ∧ V.u ≤ s'.cut.1
  second : 0 < V.w ∧ V.w ≤ s.rest ∧ V.w ≤ s'.rest
  catches : V.Catches s L
  catches' : V.Catches s' L
  clocks : ∀ (t : ℝ) (i : ℤ) (e : Bool), -V.u ≤ t → t < V.w → (t,i) ∈ V.region →
    (Launch s.axis t (i,e) ↔ Launch s'.axis t (i,e))
  entry : ∀ J, ∀ i ∈ V.first, s'.arrival V.u J i = s.arrival V.u J i + (A J : WithBot ℝ)
  exit : ∀ i ∈ V.second, s'.exit V.w i = s.exit V.w i + (H : WithBot ℝ)

lemma add_undo {x y : WithBot ℝ} {a : ℝ} (h : y = x + (a : WithBot ℝ)) :
    x = y + ((-a : ℝ) : WithBot ℝ) := by
  rw [h,add_assoc,← WithBot.coe_add,add_neg_cancel,WithBot.coe_zero,add_zero]

lemma Match.symm {A : Bool → ℝ} {H : ℝ} (h : Match s s' V L A H) :
    Match s' s V L (fun J => -A J) (-H) where
  good := h.good'
  good' := h.good
  pos := h.pos
  first := ⟨h.first.1,h.first.2.2,h.first.2.1⟩
  second := ⟨h.second.1,h.second.2.2,h.second.2.1⟩
  catches := h.catches'
  catches' := h.catches
  clocks := fun t i e h1 h2 h3 => (h.clocks t i e h1 h2 h3).symm
  entry := fun J i hi => add_undo (h.entry J i hi)
  exit := fun i hi => add_undo (h.exit i hi)

/-- A path under an option, of slack at most 5L, has a partner in the other system. It is
the same between the windows, and its score is at least the old score plus the constants. -/
theorem Match.partner {A : Bool → ℝ} {H : ℝ} (h : Match s s' V L A H) (ho : o ∈ sixOptions)
    (hp : s.Runs o J p c) (hs : s.best J - 5*L ≤ c + p.reward) :
    ∃ p' c', s'.Runs o J p' c' ∧ c + p.reward + A J + H ≤ c' + p'.reward ∧
      p'.restrict (before (-V.u)) (before V.w) = p.restrict (before (-V.u)) (before V.w) := by
  obtain ⟨hu,hu1,hu2⟩ := h.first
  obtain ⟨hw,hw1,hw2⟩ := h.second
  obtain ⟨hv1,hv2,hv3⟩ := h.catches o ho J p c hp hs
  obtain ⟨⟨hv,hf,hl⟩,hoff⟩ := hp
  have hoff : Offered s J p.start c := by cases J <;> exact hoff
  have hnu : -V.u < 0 := neg_lt_zero.mpr hu
  obtain ⟨cA,cB,cC⟩ := CuttingPlanarity.cutting s.axis
  obtain ⟨cA',cB',cC'⟩ := CuttingPlanarity.cutting s'.axis
  set m := before (-V.u)
  set n := before V.w
  have l1 : p.first ≤ m := by rw [hf]; exact before_iff.mpr (by linarith)
  have l2 : m ≤ n := before_iff.mpr (by linarith)
  have l3 : n ≤ p.last := by rw [hl]; exact before_iff.mpr hw1
  have on1 : p.On o m := ⟨layer_before _ _,l1,l2.trans l3⟩
  have on2 : p.On o n := ⟨layer_before _ _,l1.trans l2,l3⟩
  -- the three pieces
  obtain ⟨a1,s1⟩ := cA p o hv _ _ hv.1 on1.1 ⟨le_rfl,l1,l2.trans l3⟩
  obtain ⟨a2,s2⟩ := cA p o hv _ _ on1.1 on2.1 ⟨l1,l2,l3⟩
  obtain ⟨a3,s3⟩ := cA p o hv _ _ on2.1 hv.2.1 ⟨l1.trans l2,l3,le_rfl⟩
  have r1 : p.reward = (p.restrict p.first m).reward + (p.restrict m p.last).reward := by
    obtain ⟨b1,-⟩ := cA p o hv _ _ on1.1 hv.2.1 ⟨l1,l2.trans l3,le_rfl⟩
    have := (cC _ _ o a1.1 b1.1 rfl (s1 m ⟨l1,le_rfl⟩)).2.1
    rwa [cB p o hv m on1] at this
  have r2 : (p.restrict m p.last).reward =
      (p.restrict m n).reward + (p.restrict n p.last).reward := by
    have hj : (p.restrict m n).join (p.restrict n p.last) = p.restrict m p.last := by
      obtain ⟨b1,b2⟩ := cA p o hv _ _ on1.1 hv.2.1 ⟨l1,l2.trans l3,le_rfl⟩
      have := cB _ o b1.1 n ⟨on2.1,l2,l3⟩
      have e1 : (p.restrict m p.last).restrict m n = p.restrict m n :=
        restrict_twice hv on1.1 hv.2.1 l1 le_rfl l2 l3 le_rfl
      have e2 : (p.restrict m p.last).restrict n p.last = p.restrict n p.last :=
        restrict_twice hv on1.1 hv.2.1 l1 l2 l3 le_rfl le_rfl
      change ((p.restrict m p.last).restrict m n).join ((p.restrict m p.last).restrict n p.last) = _ at this
      rwa [e1,e2] at this
    have := (cC _ _ o a2.1 a3.1 rfl (s2 n ⟨l2,le_rfl⟩)).2.1
    rwa [hj] at this
  -- the entry
  have g1 : Seg s (-s.cut.1) (-V.u) p.start (p.site m) (p.restrict p.first m) := by
    refine ⟨(early_iff (o := o) hnu).mp (hf ▸ a1),?_,s1 m ⟨l1,le_rfl⟩⟩
    exact CuttingPlanarity.site_initial hv
  have k1 := le_arrival h.good hu.le hu1 hoff g1
  have k1' : ((c+(p.restrict p.first m).reward+A J:ℝ):WithBot ℝ) ≤ s'.arrival V.u J (p.site m) := by
    rw [h.entry J _ hv1,WithBot.coe_add]
    gcongr
  obtain ⟨i',c',q1,ho',hq1,he1⟩ := arrival_attained h.good' hu.le hu2
    (fun e => by rw [e] at k1'; exact absurd (le_bot_iff.mp k1') WithBot.coe_ne_bot)
  rw [he1,WithBot.coe_le_coe] at k1'
  -- the exit
  have g3 : Seg s V.w s.rest (p.site n) p.finish (p.restrict n p.last) :=
    ⟨(late_iff (o := o) hw).mp (hl ▸ a3),rfl,s3 _ ⟨l3,le_rfl⟩⟩
  have k3 := le_exit h.good (by linarith [h.good.time.1]) hw1 g3
  have k3' : (((p.restrict n p.last).reward+H:ℝ):WithBot ℝ) ≤ s'.exit V.w (p.site n) := by
    rw [h.exit _ hv2,WithBot.coe_add]
    gcongr
  obtain ⟨j',q3,hq3,he3⟩ := exit_attained h.good' (by linarith [h.good'.time.1]) hw2
    (fun e => by rw [e] at k3'; exact absurd (le_bot_iff.mp k3') WithBot.coe_ne_bot)
  rw [he3,WithBot.coe_le_coe] at k3'
  -- the middle
  have g2 : (p.restrict m n).Valid s'.axis o := by
    refine transfer a2.1 a2.1.1 a2.1.2.1 fun a b z ha hb => ?_
    refine or_congr ?_ Iff.rfl
    refine exists_congr fun t => exists_congr fun e => ?_
    constructor
    · rintro ⟨h1,rfl,rfl,h4⟩
      have hb' := after_before.mp hb
      refine ⟨(h.clocks t _ e (before_iff.mp ha) hb' ?_).mp h1,rfl,rfl,h4⟩
      have hn : before t ≤ n := before_iff.mpr hb'.le
      rw [s2 _ ⟨ha,hn⟩]
      exact hv3 _ (layer_before _ _) ha hn
    · rintro ⟨h1,rfl,rfl,h4⟩
      have hb' := after_before.mp hb
      refine ⟨(h.clocks t _ e (before_iff.mp ha) hb' ?_).mpr h1,rfl,rfl,h4⟩
      have hn : before t ≤ n := before_iff.mpr hb'.le
      rw [s2 _ ⟨ha,hn⟩]
      exact hv3 _ (layer_before _ _) ha hn
  -- join
  obtain ⟨w1,w2,w3⟩ := hq1
  obtain ⟨x1,x2,x3⟩ := hq3
  replace w1 := (early_iff (o := o) hnu).mpr w1
  replace x1 := (late_iff (o := o) hw).mpr x1
  obtain ⟨j1,j2,j3,j4⟩ := cC' q1 (p.restrict m n) o w1.1 g2 w1.2.2 w3
  obtain ⟨z1,z2,z3,z4⟩ := cC' (q1.join (p.restrict m n)) q3 o j1.1 x1.1 x1.2.1.symm
    (by
      have y1 := (cA' _ o j1.1 m n on1.1 on2.1 ⟨by rw [j1.2.1,w1.2.1]; exact before_iff.mpr (by linarith),
        l2,le_rfl⟩).2 n ⟨l2,le_rfl⟩
      have y2 : (q1.join (p.restrict m n)).restrict m n = p.restrict m n := j4
      rw [y2,s2 n ⟨l2,le_rfl⟩] at y1
      exact y1.symm.trans x2.symm)
  refine ⟨_,c',⟨⟨z1.1,?_,?_⟩,?_⟩,?_,?_⟩
  · exact z1.2.1.trans (j1.2.1.trans w1.2.1)
  · exact z1.2.2.trans x1.2.2
  · have : ((q1.join (p.restrict m n)).join q3).start = i' := w2
    cases J <;> rw [this] <;> exact ho'
  · rw [z2,j2,r1,r2]
    push_cast
    linarith
  · have e1 : ((q1.join (p.restrict m n)).join q3).restrict m n =
        (((q1.join (p.restrict m n)).join q3).restrict (q1.join (p.restrict m n)).first n).restrict m n := by
      refine (restrict_twice z1.1 ?_ on2.1 ?_ ?_ l2 le_rfl ?_).symm
      · exact j1.1.1
      · exact le_of_eq z1.2.1
      · rw [j1.2.1,w1.2.1]; exact before_iff.mpr (by linarith)
      · rw [z1.2.2,x1.2.2]; exact before_iff.mpr hw2
    have e2 : ((q1.join (p.restrict m n)).join q3).restrict (q1.join (p.restrict m n)).first n =
        q1.join (p.restrict m n) := z3
    rw [e1,e2]
    exact j4

end TetrominoDeposition.Exchange.Windows
