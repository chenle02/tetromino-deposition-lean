/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. Lower bound by summing
over the shells, and short adjustments. Adapted from Shells.Variables, modules SumLower,
Adjust, ShiftSum, SmallShift.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofPass

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

section SumLower

open Cell (AxisZ)
variable {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ : ℝ}
  {T γ D M v ε E H w : ℝ} {X : AxisZ} {o : ZeroOption} {a b : Layer}

def LeafLower (F : Shape) (T γ D M v ε E : ℝ) (X : AxisZ) : Prop :=
  ∀ (I : Band) (p : History), p.Valid X none →
    left I ≤ time p.first → time p.last ≤ right I → 0 < p.duration →
    -D ≤ time p.first → time p.last ≤ D → p.duration ≤ T → Box p none M →
    (1-ε) * F.Φ p.duration ((p.finish:ℝ)-p.start) - E * toll T γ p.duration ^ 2 ≤ p.uprightCost v

lemma point_lower (f : F.Valid S V B₀) {p : History} (hp : p.Valid X o)
    (he : time p.first = time p.last) (heps : 0 ≤ ε)
    (hE : 2*F.slope + 2 ≤ E * toll T γ 0 ^ 2) (v : ℝ) :
    (1-ε) * F.Φ p.duration ((p.finish:ℝ)-p.start) - E * toll T γ 0 ^ 2 ≤ p.uprightCost v := by
  obtain ⟨hm,hc⟩ := instant hp he v
  rw [History.duration,he,sub_self,f.at_zero]
  have hs := f.slope_pos
  linarith [mul_le_mul_of_nonneg_left hm hs.le, (abs_le.mp hc).1,
    mul_nonneg heps (mul_nonneg hs.le (abs_nonneg ((p.finish:ℝ)-p.start)))]

theorem sum_lower (f : F.Valid S V B₀) (ht : 0 < T) (hg : 0 < γ)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hE : 0 ≤ E)
    (h0 : 2*F.slope + 2 ≤ E * toll T γ 0 ^ 2)
    (hc : Cutting X) (low : LeafLower F T γ D M v ε E X)
    (part : Partition T γ o a b w)
    (ha : -D ≤ time a) (hb : time b ≤ D) (hd : time b - time a ≤ H) (hh : H ≤ T)
    {p : History} {x y : ℤ} (hp : Endpoints X o a b x y p) (hm : Box p o M) :
    (1-ε) * F.Φ (time b - time a) ((y:ℝ)-x) - E * toll T γ H * w ≤ p.uprightCost v := by
  induction part generalizing p x y with
  | point _ _ _ ht' =>
    rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
    have hh' : 0 ≤ H := by linarith
    exact (sub_le_sub_left (leaf_smaller hg ht hE hh') _).trans (point_lower f hp ht' he h0 v)
  | piece I _ _ passive lt l r =>
    rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
    exact (sub_le_sub_left (leaf_smaller hg ht hE hd) _).trans
      (low I p (passive.change hp none) l r (sub_pos.mpr lt) ha hb (hd.trans hh) hm.erase)
  | @cut a b c u w l r il ir =>
    rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
    have h1 := on_first hp
    have h2 := on_last hp
    have hm' : p.On o b := ⟨l.bounds.2.1,l.bounds.2.2,r.bounds.2.2⟩
    have hl := time_mono hm'.2.1
    have hr := time_mono hm'.2.2
    have ls := il ha (hr.trans hb) (by linarith)
      (cut_endpoints hc hp h1 hm' hm'.2.1) (cut_box hc hp h1 hm' hm)
    have rs := ir (ha.trans hl) hb (by linarith)
      (cut_endpoints hc hp hm' h2 hm'.2.2) (cut_box hc hp hm' h2 hm)
    rw [at_first hp] at ls
    rw [mul_add,cost_split hc hp hm' v]
    exact lower_join f hm'.2.1 hm'.2.2 he' ls rs

end SumLower

section Adjust

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {a b c : Layer} {M J v q s g D u w : ℝ}

def Bridge (X : AxisZ) (o : ZeroOption) (v : ℝ) (a b : Layer)
    (x : ℤ) (j : ℤ) (price : ℝ) :=
  ∃ p, Endpoints X o a b x (x+j) p ∧ p.uprightCost v ≤ price

lemma Bridge.weaken {x j : ℤ} (h : Bridge X o v a b x j u) (hu : u ≤ w) :
    Bridge X o v a b x j w :=
  h.imp fun _ h => ⟨h.1,h.2.trans hu⟩

lemma Bridge.join {x i k : ℤ} (h : Bridge X o v a b x i u)
    (h' : Bridge X o v b c (x+i) k w) (hc : Cutting X) :
    Bridge X o v a c x (i+k) (u+w) := by
  obtain ⟨p,hp,cp⟩ := h
  obtain ⟨r,hr,cr⟩ := h'
  unfold Bridge
  rw [← add_assoc]
  refine ⟨_,join_endpoints hc hp hr,?_⟩
  rw [cost_join v (hp.1.2.2.trans hr.1.2.1.symm)]
  exact add_le_add cp cr

/-- Aim for displacement s times elapsed time at price g per unit
time. Keep integer capacity r to correct subsequent rounding. Every
shift j in the indicated range is allowed, with cost proportional to
its magnitude. The window is absolute. -/
def Adjust (X : AxisZ) (o : ZeroOption) (M J v q s g D : ℝ)
    (a b : Layer) (u : ℝ) : Prop :=
  let h := time b - time a
  ∃ i r : ℤ, 0 ≤ r ∧ |(i:ℝ) - s*h| ≤ u ∧ q*h ≤ (r:ℝ) + u ∧
    ∀ j : ℤ, |j| ≤ r → |(j:ℝ)| ≤ J →
      ∀ x : ℤ, |(x:ℝ)| + |s| * h + |(j:ℝ)| + u ≤ M →
        Bridge X o v a b x (i+j) (g*h + D*(|(j:ℝ)|+u))

end Adjust

section ShiftSum

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {a b c : Layer} {M J v q s g D u w : ℝ}

lemma Adjust.join (hc : Cutting X) (hab : a ≤ b) (hbc : b ≤ c)
    (l : Adjust X o M J v q s g D a b u) (r : Adjust X o M J v q s g D b c w) :
    Adjust X o M J v q s g D a c (u+w) := by
  obtain ⟨i,l,hl,hi,hlq,hbl⟩ := l
  obtain ⟨k,r,hr,hk,hrq,hbr⟩ := r
  have he : time c - time a = (time b - time a) + (time c - time b) := by ring
  unfold Adjust
  rw [he]
  refine ⟨i+k,l+r,add_nonneg hl hr,?_,?_,?_⟩
  · rw [Int.cast_add,mul_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add hi hk)
  · rw [Int.cast_add]
    linarith
  intro t ht hJ x hx
  obtain ⟨m,n,hm,hn,eq,he'⟩ := split_shift hl hr ht
  have h := shift_window (sub_nonneg.mpr (time_mono hab)) (sub_nonneg.mpr (time_mono hbc))
    ((abs_nonneg _).trans hk) hi he' hx
  have l' := hbl m hm (by linarith [abs_nonneg (n:ℝ)]) x h.1
  have r' := hbr n hn (by linarith [abs_nonneg (m:ℝ)]) (x+(i+m)) h.2
  have hbridge := l'.join r' hc
  rw [show i+m+(k+n) = i+k+t by omega] at hbridge
  apply hbridge.weaken
  rw [← he']
  exact le_of_eq (by ring)

lemma Adjust.exact (h : Adjust X o M J v q s g D a b u)
    (hd : 0 ≤ D) (hq : 2*u ≤ q * (time b - time a)) (hu : u ≤ J)
    (x y : ℤ) (hs : s * (time b - time a) = (y:ℝ)-x)
    (hx : |(x:ℝ)| + |s| * (time b - time a) + 2*u ≤ M) :
    ∃ p, Endpoints X o a b x y p ∧ p.uprightCost v ≤ g * (time b - time a) + 2*D*u := by
  obtain ⟨i,r,_,hi,hr,hb⟩ := h
  have hc : |((y-x-i:ℤ):ℝ)| ≤ u := by
    push_cast
    rw [abs_sub_comm,← hs]
    exact hi
  have hcr : |y-x-i| ≤ r := by
    exact_mod_cast hc.trans (show u ≤ (r:ℝ) by linarith)
  obtain ⟨p,hp,hc'⟩ := hb _ hcr (hc.trans hu) x (by linarith)
  rw [show x + (i + (y-x-i)) = y by omega] at hp
  exact ⟨p,hp,hc'.trans (by linarith [mul_le_mul_of_nonneg_left hc hd])⟩

end ShiftSum

section SmallShift

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {a b c : Layer} {M J v q s g D u w : ℝ}

lemma passive_stay (hr : RegularAxis X) (ha : IsLayer o a) (hb : IsLayer o b)
    (hab : a ≤ b) (hp : Passive a b) (x : ℤ) (v : ℝ) :
    Bridge X o v a b x 0 (v*(time b-time a)) := by
  obtain ⟨p,h,hc⟩ := stay hr ((hp.sub le_rfl hab).layer ha none) ((hp.sub hab le_rfl).layer hb none)
    hab x v
  rw [Bridge,add_zero]
  exact ⟨p,hp.endpoints h o,hc⟩

lemma point_action (hr : RegularAxis X) (hc : Cutting X)
    (ha : IsLayer o a) (hb : IsLayer o b) (hab : a ≤ b) (he : time a = time b) :
    ∃ j : ℤ, |j| ≤ 1 ∧ Takes X o a b j := by
  rcases lt_trichotomy (time a) 0 with h|h|h
  · have hp : Passive a b := Or.inl (earlier (a:=b) (b:=before 0) (he.symm.trans_lt h)).le
    exact ⟨0,by simp,fun x => (passive_stay hr ha hb hab hp x 0).imp fun _ h => h.1⟩
  · exact zero_step hc ha hb hab h (he.symm.trans h)
  · have hp : Passive a b := Or.inr (earlier (a:=after 0) (b:=a) h).le
    exact ⟨0,by simp,fun x => (passive_stay hr ha hb hab hp x 0).imp fun _ h => h.1⟩

lemma adjust_point (hr : RegularAxis X) (hc : Cutting X)
    (ha : IsLayer o a) (hb : IsLayer o b) (hab : a ≤ b) (he : time a = time b)
    (hu : 1 ≤ u) (hd : 2 ≤ D) :
    Adjust X o M J v q s g D a b u := by
  obtain ⟨i,hi,hb'⟩ := point_action hr hc ha hb hab he
  refine ⟨i,0,le_rfl,?_,?_,?_⟩
  · rw [he,sub_self,mul_zero,sub_zero]
    exact (show |(i:ℝ)| ≤ 1 by exact_mod_cast hi).trans hu
  · simp [he]; linarith
  intro j hj _ x _
  have : j = 0 := abs_nonpos_iff.mp hj
  subst j
  obtain ⟨p,hp⟩ := hb' x
  have ht := hp.1.2
  have hz : time p.first = time p.last := by rw [ht.1,ht.2,he]
  have h2 := (abs_le.mp (instant hp.1.1 hz v).2).2
  simp only [he,sub_self,mul_zero,Int.cast_zero,abs_zero,zero_add,add_zero,Bridge]
  exact ⟨p,hp,h2.trans (hd.trans (le_mul_of_one_le_right (by linarith) hu))⟩

lemma adjust_short (hr : RegularAxis X) (ha : IsLayer o a)
    (hb : IsLayer o b) (hab : a ≤ b) (hp : Passive a b)
    (hs : |s| ≤ q) (hq : q ≤ 1) (hu : time b - time a ≤ u)
    (hg : 0 ≤ g) (hd : 0 ≤ D) (hv : v ≤ D) :
    Adjust X o M J v q s g D a b u := by
  have ht := sub_nonneg.mpr (time_mono hab)
  refine ⟨0,0,le_rfl,?_,?_,?_⟩
  · rw [Int.cast_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_left ht (hs.trans hq)).trans hu
  · rw [Int.cast_zero,zero_add]
    exact (mul_le_of_le_one_left ht hq).trans hu
  intro j hj _ x _
  have : j = 0 := abs_nonpos_iff.mp hj
  subst j
  simp only [add_zero,Int.cast_zero,abs_zero,zero_add]
  exact (passive_stay hr ha hb hab hp x v).weaken
    ((mul_le_mul_of_nonneg_right hv ht).trans ((mul_le_mul_of_nonneg_left hu hd).trans
      (le_add_of_nonneg_left (mul_nonneg hg ht))))

end SmallShift

end TetrominoDeposition.Shells.Variables.BarSwap
