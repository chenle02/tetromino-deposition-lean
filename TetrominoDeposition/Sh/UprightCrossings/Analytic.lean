/-
Le Chen. T:sh-order, I13e–g. D1, deterministic consequences of the panel comparisons.
Book, Chapter 20. Adapts Sh.AnchorCrossings.Analytic.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.AnalyticPanel

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter

namespace TetrominoDeposition.Sh.Upright.Crossing.Analytic

open Shells
open Cell (AxisZ)
open Variables (Scales)
open Interior (exitError)

variable {S : Scales} {g : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {q C : ℝ} {k : ℕ}
  (A : Analytic S g Φ q C k) {D Dbox u s : ℝ}

theorem dominates {K : ℕ} {L : ℝ} (hK : 1 ≤ K) (hr : A.Ready D Dbox u s)
    (hL : A.required D Dbox K u ≤ L) :
    A.price (radius D Dbox) u ≤ L ∧ A.reach (radius D Dbox) u + radius D Dbox ≤ L ∧
    exitError S (2*(D+1)*K) C u k + 3 ≤ L := by
  have hR : 0 < radius D Dbox := by unfold radius; linarith [hr.size,hr.box]
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hD : 0 < D+1 := by linarith [hr.size]
  have hF := zero_lt_one.trans_le A.hF
  have he : 0 < exitError S (radius D Dbox) C u k :=
    Interior.exit_error_pos A.phys hR hr.level A.hC
  have ht : 0 < exitError S (2*(D+1)*K) C u k :=
    Interior.exit_error_pos A.phys (by positivity) hr.level A.hC
  have hp : 0 < A.price (radius D Dbox) u := by unfold price; positivity
  have hx : 0 < A.reach (radius D Dbox) u := by unfold reach; positivity
  dsimp only [required] at hL
  refine ⟨?_,?_,?_⟩ <;> linarith only [hR,ht,hp,hx,hL]

/-- A panel contains a cheap confined connector between any two eligible endpoints. -/
theorem link (p : Panels) (hS : p.S = S) (hv : p.v = g 0) (hr : A.Ready p.D p.Dbox u p.s)
    (hP : A.price (radius p.D p.Dbox) u ≤ p.b.L)
    (hR : A.reach (radius p.D p.Dbox) u + radius p.D p.Dbox ≤ p.b.L)
    {X : AxisZ} (hX : Cutting X) {j : ℕ} {i : ℤ}
    (hc : Parts.Comparison S (g 0) Φ q C k (p.face j) p.s (p.x i) u X)
    (a b : Layer) (ha : IsLayer none a) (hb : IsLayer none b)
    (h₁ : p.face j ≤ time a) (h₂ : time b ≤ p.face j + p.s)
    (h₃ : p.s/8 ≤ time b-time a) {x y : ℤ}
    (hx : |(x:ℝ)-p.x i| ≤ radius p.D p.Dbox*p.w)
    (hy : |(y:ℝ)-p.x i| ≤ radius p.D p.Dbox*p.w) : p.link X i a x b y := by
  subst S
  have hs := zero_lt_one.trans_le (A.phys.t₀_ge.trans hr.base)
  have hw : 0 < p.w := zero_lt_one.trans_le hr.width
  have hD : 0 < radius p.D p.Dbox := by unfold radius; linarith [hr.size,hr.box]
  obtain ⟨h,⟨hac,hx',hy'⟩,he⟩ := hr.upper _ _ X hc a b ha hb h₁ h₂ h₃ x y hx hy
  refine ⟨h,hac,hx',hy',?_,?_⟩
  · have hl : p.face j ≤ time h.first := by rw [hac.2.1]; exact h₁
    have hu : time h.last ≤ p.face j+p.s := by rw [hac.2.2]; exact h₂
    rw [← hx'] at hx
    rw [← hy'] at hy
    intro t ht
    have hh : |(h.site t:ℝ)-h.start| ≤ A.reach (radius p.D p.Dbox) u*p.w :=
      A.cheap_range (hr.lower _ le_rfl) hr.base hD hr.level hX hc hac.1 hl hu hx hy he t ht
    change |(h.site t:ℝ)-p.x i| ≤ p.b.L*p.w
    refine (abs_sub_le _ (h.start:ℝ) _).trans ((add_le_add hh hx).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hR hw.le
  · rw [hv]
    exact he.trans (mul_le_mul_of_nonneg_right hP (A.phys.pos _ hs).le)

/-- One end in the core is within 2(D+1)K run widths of the origin.
Here 2 bounds the reciprocal of the strip duration. -/
theorem core_width (p : Panels) (hd : p.d = 1 ∨ p.d = 1/2)
    (hK : 1 ≤ p.K) (hr : A.Ready p.D p.Dbox u p.s) {n : ℕ} (hn : 1 ≤ n) :
    (p.D+1)*S.W p.r ≤ 2*(p.D+1)*p.K*S.W (n*p.s) := by
  have hs := zero_lt_one.trans_le (A.phys.t₀_ge.trans hr.base)
  have hk : (1:ℝ) ≤ p.K := by exact_mod_cast hK
  have hk₀ := zero_lt_one.trans_le hk
  have hd₀ : 0 < p.d ∧ p.d ≤ 1 ∧ 1/2 ≤ p.d := by rcases hd with h|h <;> rw [h] <;> norm_num
  have he : p.K*p.s = p.d*p.r := by rw [Panels.s,mul_div_cancel₀ _ hk₀.ne']
  have hp : 0 < p.r := pos_of_mul_pos_right (he ▸ mul_pos hk₀ hs : 0 < p.d*p.r) hd₀.1.le
  have hsr : p.s ≤ p.r := (le_mul_of_one_le_left hs.le hk).trans
    (he.trans_le (mul_le_of_le_one_left hp.le hd₀.2.1))
  have hw := Diameter.power_width_linear A.phys hr.base hsr
  have hq : p.r / p.s ≤ 2*p.K := by
    rw [div_le_iff₀ hs,mul_assoc,he]
    linarith only [mul_le_mul_of_nonneg_right hd₀.2.2 hp.le]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm := Diameter.power_width_mono A.phys hs (le_mul_of_one_le_left hs.le hn')
  have hf := hw.trans (mul_le_mul hq hm (zero_le_one.trans hr.width) (by positivity))
  have hD : 0 ≤ p.D+1 := by linarith [hr.size]
  refine (mul_le_mul_of_nonneg_left hf hD).trans_eq ?_
  ring

/-- The input uses the whole run for the lower estimate, including
paths with only one endpoint in the core. -/
theorem input (p : Panels) (hS : p.S = S) (hv : p.v = g 0) (hd : p.d = 1 ∨ p.d = 1/2)
    (hK : 1 ≤ p.K) (hr : A.Ready p.D p.Dbox u p.s)
    (hL : A.required p.D p.Dbox p.K u ≤ p.b.L) {X : AxisZ} (_hx : RegularAxis X)
    (hm : ∀ t ∈ Icc p.a (p.a+p.d*p.r), ∀ z, Launch X t z → z.2 = true)
    (hf : ∀ j ≤ p.K, ∀ z, ¬ Launch X (p.face j) z)
    (hc : ∀ j < p.K, ∀ i ∈ p.grid,
      Parts.Comparison S (g 0) Φ q C k (p.face j) p.s (p.x i) u X)
    (ht : ∀ j n : ℕ, 1 ≤ n → j+n ≤ p.K →
      Parts.Comparison S (g 0) Φ q C k (p.face j) (n*p.s) p.z u X) : p.input A.c X := by
  subst S
  have hs := zero_lt_one.trans_le (A.phys.t₀_ge.trans hr.base)
  have hw : 1 ≤ p.w := hr.width
  obtain ⟨hP,hR,hE⟩ := A.dominates hK hr hL
  refine ⟨hm,hf,?_,?_⟩
  · intro j hj i hi a y hy x hx
    obtain ⟨ha,⟨ha₁,ha₂⟩,hy⟩ := hy
    change p.face j+3*p.s/8 ≤ time a at ha₁
    change time a ≤ p.face j+5*p.s/8 at ha₂
    change |(y:ℝ)-p.x i| ≤ p.Dbox*p.w+1 at hy
    change |(x:ℝ)-p.x i| ≤ (2*p.D+4)*p.w at hx
    have h₁ : |(x:ℝ)-p.x i| ≤ radius p.D p.Dbox*p.w := hx.trans
      (mul_le_mul_of_nonneg_right (by unfold radius; linarith [hr.box]) (zero_le_one.trans hw))
    have h₂ : |(y:ℝ)-p.x i| ≤ radius p.D p.Dbox*p.w := by
      have h : p.Dbox+1 ≤ radius p.D p.Dbox := by unfold radius; linarith [hr.size]
      refine hy.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h (zero_le_one.trans hw)))
      linarith only [hw]
    have hface : p.face (j+1) = p.face j+p.s := by unfold Panels.face; push_cast; ring
    have h := A.link p rfl hv hr hP hR (CuttingPlanarity.cutting X) (hc j hj i hi)
    constructor
    · refine h (before (p.face j)) a (.inl rfl) ha le_rfl ?_ ?_ h₁ h₂
      · linarith only [ha₂,hs]
      · change p.s/8 ≤ time a-p.face j
        linarith only [ha₁,hs]
    · rw [hface]
      refine h a (before (p.face j+p.s)) ha (.inl rfl) ?_ le_rfl ?_ h₂ h₁
      · linarith only [ha₁,hs]
      · change p.s/8 ≤ p.face j+p.s-time a
        linarith only [ha₂,hs]
  · intro j n hn hj h hh h₁ h₂ hz
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hT := le_mul_of_one_le_left hs.le hn'
    have hB := A.phys.pos _ (hs.trans_le hT)
    have hD : 0 < 2*(p.D+1)*p.K := by
      have : 0 < p.D+1 := by linarith [hr.size]
      have : (0:ℝ) < p.K := Nat.cast_pos.mpr hK
      positivity
    have hw' := A.core_width p hd hK hr hn
    have hm : min |(h.start:ℝ)-p.z| |(h.finish:ℝ)-p.z| ≤ 2*(p.D+1)*p.K*p.S.W (n*p.s) := by
      refine le_trans ?_ hw'
      rcases hz with hz | hz
      · exact (min_le_left _ _).trans hz
      · exact (min_le_right _ _).trans hz
    have he : p.face j+n*p.s = p.face (j+n) := by unfold Panels.face; push_cast; ring
    have ha : p.face j ≤ time h.first := Variables.time_mono h₁
    have hb : time h.last ≤ p.face j+n*p.s := by rw [he]; exact Variables.time_mono h₂
    have hl := hr.lower _ hT _ _ _ _ X h hD hr.level (ht j n hn hj) hh ha hb hm
    rw [hv,c,History.displacement,Int.cast_sub,div_mul_eq_mul_div,one_mul,div_div]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hE hB.le) _).trans hl

/-- A comparison on the entire panel of a changed clock controls every
segment between points of the enlarged box, including instantaneous ones. -/
theorem changed (p : Panels) (hS : p.S = S) (hv : p.v = g 0)
    (hr : A.Ready p.D p.Dbox u p.s) (b : p.Idx) {w : ℝ} (hw : 1 ≤ w)
    (hR : exitError S (p.Dbox+1) C w k + 3 ≤ p.b.R b.2.2) {Y : AxisZ}
    (hc : Parts.Comparison S (g 0) Φ q C k (p.face b.1) p.s (p.x b.2.1) w Y) :
    ∀ h : History, h.Valid Y none →
      p.point b.1 b.2.1 h.first h.start → p.point b.1 b.2.1 h.last h.finish →
        -(p.b.R b.2.2 * p.S.B p.s) ≤ cost p.v h := by
  subst S
  intro h hh hs hf
  have ht := zero_lt_one.trans_le (A.phys.t₀_ge.trans hr.base)
  have hB := A.phys.pos _ ht
  have hD : 0 < p.Dbox+1 := by linarith [hr.box]
  obtain ⟨-,⟨h₁,-⟩,hx⟩ := hs
  change p.face b.1+3*p.s/8 ≤ time h.first at h₁
  have h₂ : time h.last ≤ p.face b.1+5*p.s/8 := hf.2.1.2
  have ha : p.face b.1 ≤ time h.first := by linarith only [h₁,ht]
  have hb : time h.last ≤ p.face b.1+p.s := by linarith only [h₂,ht]
  change |(h.start:ℝ)-p.x b.2.1| ≤ p.Dbox*p.S.W p.s+1 at hx
  have hm : |(h.start:ℝ)-p.x b.2.1| ≤ (p.Dbox+1)*p.S.W p.s := by
    linarith only [hx,hr.width]
  have hl := hr.lower _ le_rfl _ _ _ _ Y h hD hw hc hh ha hb ((min_le_left _ _).trans hm)
  have hF := zero_lt_one.trans_le A.hF
  have hn : 0 ≤ |(h.finish:ℝ)-h.start|/(2*A.F*p.S.B p.s) := by positivity
  rw [hv]
  linarith only [hl,hn,mul_le_mul_of_nonneg_right hR hB.le]

end TetrominoDeposition.Sh.Upright.Crossing.Analytic
