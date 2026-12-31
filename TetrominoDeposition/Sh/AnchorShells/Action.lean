/-
Le Chen. Square IV.2. From shell comparisons to costs on every admissible scale. Book, Chapter
20. The same test works for every option. Adapted from Shells.Variables, SlabCost,
SlabTransfer, Excursion, MatchedBridge, ActionBounds, AllScales.
-/
module

public import TetrominoDeposition.Sh.AnchorShells.Comparison

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.Square

section
open Cell (AxisZ)
variable {X Y : AxisZ} {S : Scales} {F : Shape} {V : ℝ → ℝ}
  {T A R v B₀ ε γ Z C u M h ρ E : ℝ} {j m N : ℕ} {I : Band} {o : ZeroOption}
  {a b : Layer} {p : History} {x y : ℤ}

/-- One endpoint in the window suffices. The other endpoint, which
may be the farthest site on a proposed connection, can lie outside. -/
def Single (F : Shape) (I : Band) (v ε T γ E M : ℝ) (Y : AxisZ) :=
  ∀ a b, IsLayer none a → IsLayer none b → a ≤ b →
    left I ≤ time a → time b ≤ right I → time b - time a ≤ T →
    ∀ x y : ℤ, min |(x:ℝ)| |(y:ℝ)| ≤ M →
      let h := time b - time a
      let z := (y:ℝ)-x
      (∀ p, Endpoints Y none a b x y p →
        (1-ε)*F.Φ h z - E*toll T γ h ^ 2 ≤ p.anchorCost v) ∧
      (0 < h → |z| ≤ F.q*h → E*toll T γ h ≤ h →
        ∃ p, Endpoints Y none a b x y p ∧ p.anchorCost v ≤ (1+ε)*F.Φ h z + E*toll T γ h)

lemma paid_single (s : S.Physical V) (f : F.Valid S V B₀) (ht : 1 ≤ T)
    (he : 0 ≤ ε) (hE : 0 ≤ E) (h0 : 2*F.slope+2 ≤ E*toll T (decayPower S) 0 ^ 2)
    (pay : Paid S m C u T E M I) (slab : Slab S v F ε C m I u Y) :
    Single F I v ε T (decayPower S) E M Y := by
  intro a b ha hb hab hl hr hh x y hx
  dsimp only
  have hd := time_mono hab
  have hs : time b - time a ≤ span I := by linarith [face_order I]
  obtain ⟨h1,h2⟩ := pay _ _ hh hs (le_min (abs_nonneg _) (abs_nonneg _)) hx
  rcases hd.eq_or_lt with heq|hlt
  · refine ⟨?_,fun hpos => False.elim (by linarith)⟩
    rintro p ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
    have hp' := point_lower f hp heq he h0 v
    unfold History.duration at hp'
    rw [heq,sub_self] at hp' ⊢
    exact hp'
  have hu := toll_one ht s.decay_pos hh
  have hp : 0 < T := by linarith
  have hi : E*toll T (decayPower S) (time b-time a) ^ 2 ≤
      E*toll T (decayPower S) (time b-time a) :=
    by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by unfold toll; positivity) hu) hE
  obtain ⟨hlo,hup⟩ := slab a b ha hb hl hr hlt x y
  refine ⟨fun p h => (sub_le_sub_left h2 _).trans (hlo p h),?_⟩
  intro _ hcone hlen
  obtain ⟨p,hp,hw⟩ := hup hcone (h1.trans (hi.trans hlen))
  exact ⟨p,hp,hw.trans (add_le_add le_rfl (h2.trans hi))⟩

end

section
open Cell (AxisZ)
variable {X Y : AxisZ} {S : Scales} {F : Shape} {V : ℝ → ℝ}
  {T A R v B₀ ε γ Z C u M h ρ E : ℝ} {j m N : ℕ} {I : Band} {o : ZeroOption}
  {a b : Layer} {p : History} {x y : ℤ}

/-- The representative and its ordinary bounds work on every
subinterval in this shell, including intervals chosen from a path. -/
def Exhibits (F : Shape) (I : Band) (v ε T γ E M : ℝ) (X : AxisZ) :=
  RegularAxis X ∧ Clear I X ∧
    ∃ Y, RegularAxis Y ∧ Clear I Y ∧ Matches I M X Y ∧ Single F I v ε T γ E M Y

lemma exhibits (s : S.Physical V) (f : F.Valid S V B₀)
    (hm : 1 ≤ m) (hN : 1 ≤ decayPower S * (N:ℝ)) (hρ : 0 < ρ)
    (hZ : 1 ≤ Z) (hslow : slow m N ρ) (hC : 1 ≤ C) (he : 0 ≤ ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ j T A, Scope S j N T A →
      ∀ E : ℝ, L*S.B T*A ≤ E → 2*F.slope+2 ≤ E*toll T (decayPower S) 0 ^ 2 →
      ∀ I X, span I ≤ A^N*T → Windows S v F ε C m I (allowance ρ Z I j) X →
        Exhibits F I v ε T (decayPower S) E (A^N*S.W T) X := by
  obtain ⟨L,hL,h⟩ := paid_cover s hm hN hρ hZ hslow hC
  refine ⟨L,hL,?_⟩
  intro j T A c E hE h0 I X hi hw
  obtain ⟨k,hk,hp⟩ := h _ _ _ c I hi
  obtain ⟨hx,cx,n,hn,h'⟩ := hw
  obtain ⟨Y,hy,cy,match',slab⟩ := h' k
  obtain ⟨ht,ha⟩ := c.nonneg s
  have hbp := s.pos _ ht
  have hE' : 0 ≤ E := le_trans (by have := zero_lt_one.trans_le hL; positivity) hE
  exact ⟨hx,cx,Y,hy,cy,(fun p hb => match' p (hb.trans hk)),
    paid_single s f (s.t₀_ge.trans c.ht) he hE' h0 ((hp n hn).more hE) slab⟩

lemma exhibits_low (hr : 1 ≤ R)
    (h : ∀ I, span I ≤ R → Exhibits F I v ε T γ E M X) :
    LeafLower F T γ R M v ε E X := by
  intro I p hp hl hu hd h1 h2 ht hm
  have hab : time p.first < time p.last := sub_pos.mp hd
  obtain ⟨hx,cx,Y,hy,cy,he,single⟩ := h I (band_size hr hl hu hab.le h1 h2)
  have hp' := valid_match he hx hy cx cy hl hu hm hp
  have hprice := single p.first p.last hp.1 hp.2.1 hp.2.2.1 hl hu ht p.start p.finish
    (min_le_of_left_le (box_first hp hm))
  exact hprice.1 p ⟨⟨hp',rfl,rfl⟩,rfl,rfl⟩

end

section
open Cell (AxisZ)
variable {X Y : AxisZ} {S : Scales} {F : Shape} {V : ℝ → ℝ}
  {T A R v B₀ ε γ Z C u M h ρ E : ℝ} {j m N : ℕ} {I : Band} {o : ZeroOption}
  {a b : Layer} {p : History} {x y : ℤ}

lemma Single.price (H : Single F I v ε T γ E M Y)
    (f : F.Valid S V B₀) (he : ε ≤ 1/2) (ht : 1 ≤ T) (hg : 0 < γ) (hE : 0 ≤ E)
    (hp : Endpoints Y none a b x y p) (hl : left I ≤ time a)
    (hr : time b ≤ right I) (hh : time b - time a ≤ T)
    (hm : min |(x:ℝ)| |(y:ℝ)| ≤ M) :
    F.Φ (time b-time a) ((y:ℝ)-x) ≤ 2*(p.anchorCost v + E) := by
  have hv := hp
  rcases hv with ⟨⟨hv,rfl,rfl⟩,_,_⟩
  have h := (H _ _ hv.1 hv.2.1 hv.2.2.1 hl hr hh _ _ hm).1 _ hp
  exact half_price f he (sub_nonneg.mpr (time_mono hv.2.2.1))
    ((sub_le_sub_left (mul_le_of_le_one_right hE (toll_sq ht hg hh)) _).trans h)

end

section
open Cell (AxisZ)
variable {X Y : AxisZ} {S : Scales} {F : Shape} {V : ℝ → ℝ}
  {T A R v B₀ ε γ Z C u M h ρ E : ℝ} {j m N : ℕ} {I : Band} {o : ZeroOption}
  {a b : Layer} {p : History} {x y : ℤ}

variable {G L W : ℝ}

lemma Single.confined (H : Single F I v ε T γ E W Y) (hc : Cutting Y)
    (s : S.Physical V) (f : F.Valid S V B₀)
    (lin : LinearAt S F T) (ht : 1 ≤ T) (hg : 0 < γ) (hE : 0 ≤ E) (he : ε ≤ 1/2)
    (hu : 2*(2*G+3*E) ≤ L*S.B T)
    (hW : M ≤ W) (hW' : M + (1+F.C*L)*S.W T ≤ W)
    (hp : Endpoints Y none a b x y p) (hl : left I ≤ time a)
    (hr : time b ≤ right I) (hh : time b - time a ≤ T)
    (hx : |(x:ℝ)| ≤ M) (hy : |(y:ℝ)| ≤ M) (hcost : p.anchorCost v ≤ 2*G+E) :
    Box p none W := by
  rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
  intro c h
  have ha := time_mono h.2.1
  have hb := time_mono h.2.2
  have h1 := cut_endpoints hc hp (on_first hp) h h.2.1
  rw [at_first hp] at h1
  have h2 := cut_endpoints hc hp h (on_last hp) h.2.2
  have l := H.price f he ht hg hE h1 hl (hb.trans hr) (by linarith)
    (min_le_of_left_le (hx.trans hW))
  have r := H.price f he ht hg hE h2 (hl.trans ha) hr (by linarith)
    (min_le_of_right_le (hy.trans hW))
  have h3 := f.nonneg _ ((p.site p.last:ℝ) - p.site c) (sub_nonneg.mpr hb)
  rw [cost_split hc hp h v] at hcost
  exact from_anchor hx (lin.disp s f (by linarith) (sub_nonneg.mpr ha)
    (by linarith) (by linarith only [l,r,h3,hcost,hu])) hW'

lemma Exhibits.offer (ex : Exhibits F I v ε T γ E W X)
    (cut : ∀ Y, RegularAxis Y → Cutting Y) (s : S.Physical V)
    (f : F.Valid S V B₀) (lin : LinearAt S F T)
    (ht : 1 ≤ T) (hg : 0 < γ) (hE : 0 ≤ E) (he : ε ≤ 1/2)
    (hu : 2*(2*G+3*E) ≤ L*S.B T)
    (hW : M ≤ W) (hW' : M + (1+F.C*L)*S.W T ≤ W)
    (ha : IsLayer o a) (hb : IsLayer o b) (hp : Passive a b)
    (hl : left I ≤ time a) (hr : time b ≤ right I) (hh : time a < time b)
    (hd : time b - time a ≤ T) (hc : E*toll T γ (time b-time a) ≤ time b-time a) :
    Offer F v ε M G (E*toll T γ (time b-time a)) X o a b := by
  obtain ⟨hx,cx,Y,hy,cy,mxy,H⟩ := ex
  have hab := (earlier hh).le
  intro x i h1 h2 hcone hprice
  have hy' : |((x+i:ℤ):ℝ)| ≤ M := by rwa [Int.cast_add]
  have heq : ((x+i:ℤ):ℝ) - x = i := by simp
  have hf := (H a b ((hp.sub le_rfl hab).layer ha none) ((hp.sub hab le_rfl).layer hb none)
    hab hl hr hd x (x+i) (min_le_of_left_le (h1.trans hW))).2
  rw [heq] at hf
  obtain ⟨p,hen,hw⟩ := hf (sub_pos.mpr hh) hcone hc
  have hsmall : p.anchorCost v ≤ 2*G+E := by
    have h4 := mul_le_mul_of_nonneg_right he (f.nonneg _ (i:ℝ) (sub_nonneg.mpr hh.le))
    have hh' := f.nonneg _ (i:ℝ) (sub_nonneg.mpr hh.le)
    linarith [mul_le_of_le_one_right hE (toll_one ht hg hd)]
  have hbox := H.confined (cut _ hy) s f lin ht hg hE he hu hW hW' hen hl hr hd h1 hy' hsmall
  refine ⟨p,hp.endpoints (o:=none) ?_ o,hw⟩
  rcases hen with ⟨⟨hen,rfl,rfl⟩,hs,ht⟩
  exact ⟨⟨valid_match mxy.symm hy hx cy cx hl hr hbox hen,rfl,rfl⟩,hs,ht⟩

lemma exhibits_up (hR : 1 ≤ R)
    (h : ∀ I, span I ≤ R → Exhibits F I v ε T γ E W X)
    (cut : ∀ Y, RegularAxis Y → Cutting Y) (s : S.Physical V)
    (f : F.Valid S V B₀) (lin : LinearAt S F T)
    (ht : 1 ≤ T) (hg : 0 < γ) (hE : 0 ≤ E) (he : ε ≤ 1/2)
    (hu : 2*(2*G+3*E) ≤ L*S.B T)
    (hW : M ≤ W) (hW' : M + (1+F.C*L)*S.W T ≤ W) :
    LeafUpper F T γ R M G v ε E X o := by
  intro I a b ha hb hp hl hr hh hd hl' hT hc
  exact (h I (band_size hR hl hr hh.le hd hl')).offer cut s f lin ht hg hE he hu hW hW'
    ha hb hp hl hr hh hT hc

end

section
open Cell (AxisZ)
variable {X Y : AxisZ} {S : Scales} {F : Shape} {V : ℝ → ℝ}
  {T A R v B₀ ε γ Z C u M h ρ E : ℝ} {j m N : ℕ} {I : Band} {o : ZeroOption}
  {a b : Layer} {p : History} {x y : ℤ}

/-- The same radius and assignment are used in both directions of
comparison. N can be chosen as large as needed, before choosing ρ.
An amplitude A covers both ratios of r to T by A^N. -/
structure Action (S : Scales) (F : Shape) (v ε q L : ℝ) (N j : ℕ) (X : AxisZ) : Prop where
  cut : Cutting X
  lower : ∀ T A : ℝ, L ≤ T → L ≤ A → Scope S j N T A → ∀ o,
    Below F T (decayPower S) (A^N*T) (A^N*S.W T) v ε (A^3*S.B T) X o
  upper : ∀ T A : ℝ, L ≤ T → L ≤ A → Scope S j N T A → 2*(A^3*S.B T) ≤ q*T → ∀ o,
    Above F T (A^N*T) (A^N*S.W T) (A^N*S.B T) v ε q (A^3*S.B T) X o

def Rates (S : Scales) (F : Shape) (T A v : ℝ) (N : ℕ) (X : AxisZ)
    (ε : ℝ) :=
  ∀ I, span I ≤ A^N*T →
    Exhibits F I v ε T (decayPower S) (A^2*S.B T) (A^(N+1)*S.W T) X

lemma assemble {D : ℝ} (s : S.Physical V) (f : F.Valid S V B₀)
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) (cut : ∀ Y, RegularAxis Y → Cutting Y)
    (hr : RegularAxis X) (hd : 2*F.C+1 ≤ D) (hv : v ≤ D)
    (ht : S.t₀ ≤ T) (hb : 1 ≤ S.B T) (lin : LinearAt S F T)
    (ha : room F ≤ A) (hD : 2*D*totalCharge (decayPower S) ≤ A)
    (hN : 3 ≤ N)
    (h0 : 2*F.slope+2 ≤ A^2 * S.B T * toll T (decayPower S) 0 ^ 2)
    (h1 : 1 ≤ A^2 * S.B T * toll T (decayPower S) 0)
    (h2 : 1 ≤ speedCap F*(A^2 * S.B T * toll T (decayPower S) 0))
    (h : Rates S F T A v N X ε) (o : ZeroOption) :
    Below F T (decayPower S) (A^N*T) (A^N*S.W T) v ε (A^3*S.B T) X o ∧
    (2*(A^3*S.B T) ≤ speedCap F*T →
      Above F T (A^N*T) (A^N*S.W T) (A^N*S.B T) v ε (speedCap F) (A^3*S.B T) X o) := by
  have hA := (room_ge f).trans ha
  have hT := s.t₀_ge.trans ht
  have hp := s.t₀_pos.trans_le ht
  have hR := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=N) hA) hT
  have hE : 0 ≤ A^2*S.B T := mul_nonneg (sq_nonneg _) (zero_le_one.trans hb)
  obtain ⟨l,r⟩ := tall_margin s.decay_pos (by linarith [f.C_ge] : 2 ≤ D) hD (zero_le_one.trans hb)
  obtain ⟨L,hL,hW,hW'⟩ := fit_room f ha hN hb
  have he1 : ε ≤ 1 := by linarith
  constructor
  · intro p h₁ h₂ h₃ h₄ h₅
    exact total_lower f hT s.decay_pos he he1 hE h0 l (cut _ hr) (exhibits_low hR h)
      o p h₁ h₂ h₃ h₄ (h₅.mono (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hA (Nat.le_succ N)) (s.W_pos hp).le))
  · intro hq
    exact total_upper f hT s.decay_pos he he1 hE h1 (cap_small f) (min_le_left _ _) h2
      hd hv r hq hr (cut _ hr) (exhibits_up hR h cut s f lin hT s.decay_pos hE he' hL hW hW')

end

section
open Cell (AxisZ)
variable {X Y : AxisZ} {S : Scales} {F : Shape} {V : ℝ → ℝ}
  {T A R v B₀ ε γ Z C u M h ρ E : ℝ} {j m N : ℕ} {I : Band} {o : ZeroOption}
  {a b : Layer} {p : History} {x y : ℤ}

theorem action_of_windows (s : S.Physical V) (f : F.Valid S V B₀)
    (hm : 1 ≤ m) (hn : 3 ≤ N) (hN : 1 ≤ decayPower S * ((N+1:ℕ):ℝ))
    (hρ : 0 < ρ) (hZ : 1 ≤ Z) (hslow : slow m (N+1) ρ)
    (hC : 1 ≤ C) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (cut : ∀ Y, RegularAxis Y → Cutting Y) (v : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ j X,
      (∀ I, Windows S v F ε C m I (allowance ρ Z I j) X) →
        Action S F v ε (speedCap F) L N j X := by
  let D := max (2*F.C+1) v
  obtain ⟨C₁,_,hex⟩ := exhibits (v:=v) s f hm hN hρ hZ hslow hC he
  obtain ⟨K,_,hK⟩ := s.vanish
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and
    ((s.grow.eventually (eventually_ge_atTop (1:ℝ))).and (f.linear.and
      ((eventually_ge_atTop C₁).and ((eventually_ge_atTop (room F)).and
        ((eventually_ge_atTop (2*D*totalCharge (decayPower S))).and ((eventually_ge_atTop K).and
          ((eventually_ge_atTop (2*F.slope+2)).and (eventually_ge_atTop (1/speedCap F))))))))))
  refine ⟨L,(hL L le_rfl).1,?_⟩
  intro j X hw
  have hr := (hw (true,0)).1
  have h : ∀ T A, L ≤ T → L ≤ A → Scope S j N T A → ∀ o,
      Below F T (decayPower S) (A^N*T) (A^N*S.W T) v ε (A^3*S.B T) X o ∧
      (2*(A^3*S.B T) ≤ speedCap F*T →
        Above F T (A^N*T) (A^N*S.W T) (A^N*S.B T) v ε (speedCap F) (A^3*S.B T) X o) := by
    intro T A hT hA c o
    obtain ⟨_,hb,hl,_⟩ := hL T hT
    obtain ⟨ha,_,_,h₁,hroom,hD,hk,hfa,hq⟩ := hL A hA
    obtain ⟨h0,h1,h2⟩ := zero_charge s c.ht (cap_pos f) (hK T c.ht) ha hk hfa hq
    refine assemble s f he he' cut hr (le_max_left _ _) (le_max_right _ _) c.ht hb hl
      hroom hD hn h0 h1 h2 ?_ o
    have ht := (c.nonneg s).1
    have he₁ : C₁*S.B T*A ≤ A^2*S.B T := by
      linarith only [mul_le_mul_of_nonneg_right h₁
        (mul_nonneg (s.pos T ht).le (zero_le_one.trans ha))]
    intro I hI
    exact hex j T A (c.raise (Nat.le_succ N)) _ he₁ h0 I X
      (hI.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (Nat.le_succ N)) ht.le)) (hw I)
  exact ⟨cut _ hr,(fun T A ht ha c o => (h T A ht ha c o).1),
    fun T A ht ha c hq o => (h T A ht ha c o).2 hq⟩

end

end TetrominoDeposition.Shells.Variables.Square
