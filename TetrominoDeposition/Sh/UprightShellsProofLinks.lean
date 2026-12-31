/-
Le Chen. T:sh-order, I10g, P:sh-bar-count IV.2. Book, Chapter 20. Upper estimate by
joining adjustments, including the cut. Adapted from Shells.Variables, modules LargeShift,
SumUpper, TotalLower, TotalUpper.
-/
module

public import TetrominoDeposition.Sh.UprightShellsProofCharge

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables.BarSwap

section LargeShift

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {a b c : Layer} {M J v q s g D u w : ℝ}

variable {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ ε G : ℝ}

def Offer (F : Shape) (v ε M G u : ℝ) (X : AxisZ) (o : ZeroOption) (a b : Layer) :=
  let h := time b - time a
  ∀ x j : ℤ, |(x:ℝ)| ≤ M → |(x:ℝ)+j| ≤ M → |(j:ℝ)| ≤ F.q*h → F.Φ h j ≤ G →
    Bridge X o v a b x j ((1+ε)*F.Φ h j + u)

lemma adjust_large (f : F.Valid S V B₀)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hd : 2*F.C+1 ≤ D)
    (hs : |s| ≤ q) (hq : 3*q ≤ F.q)
    (hh : 0 < time b - time a) (hu : 1 ≤ u) (hqu : 1 ≤ q*(time b - time a))
    (hG : (time b - time a)*F.Φ 1 s + F.C*(J+1) ≤ G)
    (offer : Offer F v ε M G u X o a b) :
    Adjust X o M J v q s ((1+ε)*F.Φ 1 s) D a b u := by
  let h := time b - time a
  change 0 < h at hh
  have huq : 1 ≤ q*h := hqu
  have hi : |(⌊s*h⌋:ℝ)-s*h| ≤ 1 := abs_le.mpr
    ⟨by linarith [Int.lt_floor_add_one (s*h)],by linarith [Int.floor_le (s*h)]⟩
  refine ⟨⌊s*h⌋,⌊q*h⌋,Int.floor_nonneg.mpr (zero_le_one.trans huq),hi.trans hu,
    (Int.lt_floor_add_one (q*h)).le.trans (by linarith),?_⟩
  intro j hj hj' x hx
  change |(x:ℝ)| + |s| * h + |(j:ℝ)| + u ≤ M at hx
  have hl : |(⌊s*h⌋:ℝ)| ≤ |s| * h + 1 := by
    have hb := abs_add_le ((⌊s*h⌋:ℝ)-s*h) (s*h)
    rw [sub_add_cancel,abs_mul,abs_of_pos hh] at hb
    linarith
  have hc := abs_add_le (⌊s*h⌋:ℝ) (j:ℝ)
  have hw := price_floor f hh.le s j
  apply Bridge.weaken (offer x _ ?_ ?_ ?_ ?_)
  · rw [Int.cast_add]
    exact price_joined f he he' hd (abs_nonneg _) hu hw
  · linarith [mul_nonneg (abs_nonneg s) hh.le,abs_nonneg (j:ℝ)]
  · rw [Int.cast_add]; linarith [abs_add_le (x:ℝ) ((⌊s*h⌋:ℝ)+j)]
  · rw [Int.cast_add]
    have hj'' : |(j:ℝ)| ≤ (⌊q*h⌋:ℝ) := by exact_mod_cast hj
    change _ ≤ F.q * h
    linarith [Int.floor_le (q*h),mul_le_mul_of_nonneg_right hs hh.le,
      mul_le_mul_of_nonneg_right hq hh.le]
  · rw [Int.cast_add]
    exact hw.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add_left hj' 1) (zero_le_one.trans f.C_ge))).trans hG)

end LargeShift

section SumUpper

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {a b c : Layer} {M J v q s g D u w : ℝ}

variable {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ ε G E T γ R : ℝ}

def LeafUpper (F : Shape) (T γ R M G v ε E : ℝ) (X : AxisZ) (o : ZeroOption) : Prop :=
  ∀ (I : Band) (a b : Layer), IsLayer o a → IsLayer o b → Passive a b →
    left I ≤ time a → time b ≤ right I → time a < time b →
    -R ≤ time a → time b ≤ R → time b - time a ≤ T →
    E*toll T γ (time b-time a) ≤ time b-time a →
    Offer F v ε M G (E*toll T γ (time b-time a)) X o a b

theorem sum_upper (f : F.Valid S V B₀) (ht : 0 < T) (hg : 0 < γ)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hE : 0 ≤ E) (h0 : 1 ≤ E * toll T γ 0)
    (hs : |s| ≤ q) (hq : 3*q ≤ F.q) (hq' : q ≤ 1) (hq0 : 1 ≤ q*(E*toll T γ 0))
    (hd : 2*F.C+1 ≤ D) (hv : v ≤ D) (hG : T*F.Φ 1 s + F.C*(J+1) ≤ G)
    (hr : RegularAxis X) (hc : Cutting X)
    (upper : LeafUpper F T γ R M G v ε E X o)
    (part : Partition T γ o a b w)
    (ha : -R ≤ time a) (hb : time b ≤ R) (hlen : time b - time a ≤ T) :
    Adjust X o M J v q s ((1+ε)*F.Φ 1 s) D a b (E*w) := by
  have h2 : 2 ≤ D := by linarith [f.C_ge]
  have hq0' := (abs_nonneg _).trans hs
  have hg' := f.nonneg 1 s zero_le_one
  induction part with
  | point la lb le ht' => exact adjust_point hr hc la lb le ht' h0 h2
  | @piece a b I la lb pass lt hleft hright =>
    have ht0 := sub_pos.mpr lt
    have hcst := mul_le_mul_of_nonneg_left (toll_mono ht hg ht0.le) hE
    rcases le_total (E*toll T γ (time b-time a)) (time b-time a) with h|h
    · exact adjust_large f he he' hd hs hq ht0 (h0.trans hcst)
        (hq0.trans (mul_le_mul_of_nonneg_left (hcst.trans h) hq0'))
        ((add_le_add (mul_le_mul_of_nonneg_right hlen hg') le_rfl).trans hG)
        (upper I a b la lb pass hleft hright lt ha hb hlen h)
    · exact adjust_short hr la lb (earlier lt).le pass hs hq' h
        (mul_nonneg (by linarith) hg') (by linarith) hv
  | cut l r il ir =>
    have hl := time_mono l.bounds.2.2
    have hr := time_mono r.bounds.2.2
    rw [mul_add]
    exact (il ha (hr.trans hb) (by linarith)).join hc l.bounds.2.2 r.bounds.2.2
      (ir (ha.trans hl) hb (by linarith))

end SumUpper

section TotalLower

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption} {a b : Layer} {p : History}
  {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ v ε T γ R M E U : ℝ}

def Below (F : Shape) (T γ R M v ε U : ℝ) (X : AxisZ) (o : ZeroOption) :=
  ∀ p : History, p.Valid X o → -R ≤ time p.first → time p.last ≤ R →
    p.duration ≤ T → Box p o M →
    (1-ε)*F.Φ p.duration ((p.finish:ℝ)-p.start) - U*toll T γ p.duration ≤ p.uprightCost v

def Above (F : Shape) (T R M G v ε q U : ℝ) (X : AxisZ) (o : ZeroOption) :=
  ∀ a b, IsLayer o a → IsLayer o b → -R ≤ time a → time b ≤ R →
    time b - time a = T → ∀ x y : ℤ, |(x:ℝ)| ≤ M → |(y:ℝ)| ≤ M →
      |(y:ℝ)-x| ≤ q*T → F.Φ T ((y:ℝ)-x) ≤ G →
      ∃ p, Endpoints X o a b x y p ∧ p.uprightCost v ≤ (1+ε)*F.Φ T ((y:ℝ)-x) + U

theorem total_lower (f : F.Valid S V B₀) (ht : 1 ≤ T) (hg : 0 < γ)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hE : 0 ≤ E)
    (h0 : 2*F.slope + 2 ≤ E * toll T γ 0 ^ 2)
    (hu : E * totalCharge γ ≤ U) (hc : Cutting X)
    (low : LeafLower F T γ R M v ε E X) (o : ZeroOption) :
    Below F T γ R M v ε U X o := by
  intro p hp ha hb hh hm
  have ht' : 0 < T := by linarith
  obtain ⟨w,hw,hc'⟩ := divide ht hg hp.1 hp.2.1 hp.2.2.1 hh
  have h := sum_lower f ht' hg he he' hE h0 hc low hw ha hb le_rfl hh
    (show Endpoints X o p.first p.last p.start p.finish p from ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩) hm
  have h1 := (mul_le_mul_of_nonneg_left hc' hE).trans hu
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ toll T γ p.duration by unfold toll; positivity)
  rw [mul_right_comm] at h2
  exact (sub_le_sub_left h2 _).trans h

end TotalLower

section TotalUpper

open Cell (AxisZ)
variable {X : AxisZ} {o : ZeroOption}
  {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ v ε T γ R M G E U q D : ℝ}

theorem total_upper (f : F.Valid S V B₀) (ht : 1 ≤ T) (hg : 0 < γ)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hE : 0 ≤ E) (h0 : 1 ≤ E * toll T γ 0)
    (hq : 3*q ≤ F.q) (hq' : q ≤ 1) (hq0 : 1 ≤ q*(E*toll T γ 0))
    (hd : 2*F.C+1 ≤ D) (hv : v ≤ D)
    (hu : 2*D*(E * totalCharge γ) ≤ U) (huq : 2*U ≤ q*T)
    (hr : RegularAxis X) (hc : Cutting X)
    (upper : LeafUpper F T γ R (3*M+2*U) (G+F.C*(U+1)) v ε E X o) :
    Above F T R M G v ε q U X o := by
  intro a b la lb ha hb h x y hx hy hx' hg'
  have ht' : 0 < T := by linarith
  have hab := (earlier (a:=a) (b:=b) (sub_pos.mp (h.trans_gt ht'))).le
  obtain ⟨w,hw,hc'⟩ := divide ht hg la lb hab h.le
  let s := ((y:ℝ)-x)/T
  have hs : |s| ≤ q := by
    unfold s
    rw [abs_div,abs_of_pos ht']
    exact (div_le_iff₀ ht').mpr hx'
  have hg1 : T * F.Φ 1 s = F.Φ T ((y:ℝ)-x) := (f.at_ratio ht' _).symm
  have htotal := sum_upper f ht' hg he he' hE h0 hs hq hq' hq0 hd hv
    (le_trans (add_le_add hg1.le le_rfl) (add_le_add hg' le_rfl)) hr hc upper hw ha hb h.le
  have hw0 := hw.nonneg ht'
  have hd' : 1 ≤ 2*D := by linarith [f.C_ge]
  have hdu := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc' hE) (zero_le_one.trans hd')).trans hu
  have hu' : E*w ≤ U := (le_mul_of_one_le_left (mul_nonneg hE hw0) hd').trans hdu
  have hts : s*T = (y:ℝ)-x := div_mul_cancel₀ _ ht'.ne'
  have has : |s| * T ≤ 2*M := by
    rw [← show |s*T| = |s| * T by rw [abs_mul,abs_of_pos ht'], hts]
    linarith [abs_sub (y:ℝ) (x:ℝ)]
  obtain ⟨p,hp,hprice⟩ := htotal.exact (by linarith) (by rw [h]; linarith)
    hu' x y (by rw [h]; exact hts) (by rw [h]; linarith)
  refine ⟨p,hp,?_⟩
  rw [h,mul_assoc (1+ε),mul_comm (F.Φ 1 s),hg1] at hprice
  exact hprice.trans (add_le_add le_rfl hdu)

end TotalUpper

end TetrominoDeposition.Shells.Variables.BarSwap
