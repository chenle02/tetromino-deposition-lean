/-
Le Chen. A1 for pairs, Chapter 20. Adapted from Sh/CutMass/Free/Control and
Shells/Intervals/Control. Both endpoints are fixed here.
-/
module

public import TetrominoDeposition.Sh.PanelLayers.MotionCost

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter

namespace TetrominoDeposition.Sh.PanelLayers

open Shells Shells.Variables
open Cell (AxisZ)
open Sh.SlabCost (cost)
open Cuts.Parts.Supply.Free (Env Upper Lower disp pieces confine_all)
open Shells.Intervals (slope_le size_test size_one)

variable {S : Scales} {F : Shape} {V : ℝ → ℝ} {B₀ J ε K : ℝ}

/-- One simultaneous cost comparison controls every prescribed pair in
the displacement window, at all cutoffs passing the size test. -/
theorem controlled (f : S.Physical V) (g : F.Valid S V B₀) (even : ∀ x, V (-x) = V x)
    (hB : 1 < B₀) (hJ : 2 ≤ J) (hr : B₀ * (S.R * J^S.b)^2 ≤ J/4) (hε : 0 < ε)
    (small : 20*J*ε ≤ 1) (hK : 1 ≤ K) {C : ℝ} (hC : 1 ≤ C) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (C' : ℝ) (k' n : ℕ), C ≤ C' ∧ 1 ≤ k' ∧ (k':ℝ) < n*(1-2*S.b) ∧
      ∀ (a T : ℝ) (y : ℤ) (u : ℝ) (X : AxisZ), S.t₀ ≤ T → 1 ≤ u → Cutting X →
        Sh.SlabCost.Comparison S (V 0) F ε C k a T y u X →
        Controlled S (V 0) K C' k' n a T y u X := by
  have hK0 : 0 ≤ K := by linarith
  have hCF : 0 < F.C := zero_lt_one.trans_le g.C_ge
  have hε2 : ε ≤ 1/2 := by nlinarith
  have hδ := g.δ_pos
  have hq := g.q_pos
  -- The endpoints fit in the first window. The second includes all visited sites.
  obtain ⟨E₁, hE₁, use₁⟩ := pieces f g hε.le hC hK0 k
  let c₁ := 2*F.C*(1+K)^F.m + 1 + K
  have hc₁ : 0 ≤ c₁ := by positivity
  let c₂ := 1 + F.C*(2*(c₁+2))
  have hc₂ : 0 ≤ c₂ := by positivity
  obtain ⟨E₂, hE₂, use₂⟩ := pieces f g hε.le hC
    (mul_nonneg hc₂ (zero_le_one.trans hE₁)) k
  let E := E₁+E₂
  have hE : 1 ≤ E := by simp only [E]; linarith
  let Y := 1 + 4*F.C*(4+K)*J + 2*c₂
  have hY : 1 ≤ Y := by
    have : 0 ≤ 4*F.C*(4+K)*J := by positivity
    simp only [Y]; linarith
  let Z := B₀*Y
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hB.le hY
  -- The size exponent must dominate the loss from the polynomial bound.
  have hb : 0 < 1-2*S.b := by linarith [f.b_lt]
  let k' := k*(F.m+1)
  have hkk : k ≤ k' := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨n, hn⟩ := exists_nat_gt ((k':ℝ)/(1-2*S.b))
  rw [div_lt_iff₀ hb] at hn
  have hkn : (k:ℝ) ≤ n*(1-2*S.b) := (show (k:ℝ) ≤ k' by exact_mod_cast hkk).trans hn.le
  have hkn' : k ≤ n := by
    have h1 : (n:ℝ)*(1-2*S.b) ≤ n := mul_le_of_le_one_right n.cast_nonneg
      (by linarith [f.b_pos])
    exact_mod_cast hkn.trans h1
  -- the size test
  let G := Y*E/F.δ + Z*E/F.q + K/F.q
  have hG1 : 0 ≤ Y*E/F.δ := by positivity
  have hG2 : 0 ≤ Z*E/F.q := by positivity
  have hG3 : 0 ≤ K/F.q := by positivity
  obtain ⟨Q, hQ, test⟩ := size_test f hkn G (by positivity)
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (g.linear.and g.polynomial)
  let A := 2*(1 + F.C*(2*(2*F.C*(1+Z)^F.m + 3 + K))) * E^(F.m+1)
  have hA : 0 ≤ A := by positivity
  refine ⟨C+Q+E+|t₁|+A, k', n, by linarith [abs_nonneg t₁], Nat.mul_pos hk (by omega), hn, ?_⟩
  intro a T y u X hT hu hcut slab D s hD hs L size
  have hs0 := f.t₀_pos.trans_le hs
  have hT0 := f.t₀_pos.trans_le hT
  have hL : 1 ≤ L := size_one (T := T) (t := s) hu hT0.le hs0 (by linarith)
  have hLk : 1 ≤ L^k := one_le_pow₀ hL
  have hLn : 1 ≤ L^n := one_le_pow₀ hL
  have hL0 : 0 ≤ L := by linarith
  have part {q : ℝ} (hq0 : 0 ≤ q) (h : q ≤ C+Q+E+|t₁|+A) : q*L^n ≤ s :=
    (mul_le_mul_of_nonneg_right h (by linarith)).trans size
  have hts := test L s hL hs (part (by linarith) (by linarith [abs_nonneg t₁]))
  have hEs : E*L^k ≤ s := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hkn')
    (by linarith)).trans (part (by linarith) (by linarith [abs_nonneg t₁]))
  have hlarge : t₁ ≤ s := (le_abs_self _).trans ((le_mul_of_one_le_right (abs_nonneg _) hLn).trans
    (part (abs_nonneg _) (by linarith)))
  have hWs := f.W_pos hs0
  have tail {q : ℝ} (h : q ≤ G) : q*L^k * S.W s ≤ s := by
    refine le_trans ?_ hts
    gcongr
  have linear : ∀ l, s ≤ l → ∀ x, S.W l ≤ |x| → S.B l * (|x| / S.W l) / F.C ≤ F.Φ l x :=
    fun l hl => (ht₁ l (hlarge.trans hl)).1
  have poly : ∀ l, s ≤ l → ∀ x, |x| ≤ F.q*l → F.Φ l x ≤ F.C * S.B l * (1 + |x|/S.W l)^F.m :=
    fun l hl => (ht₁ l (hlarge.trans hl)).2
  have cone {l : ℝ} (hl : s ≤ l) : K * S.W l ≤ F.q*l := by
    have h1 : K/F.q * S.W s ≤ s := by
      refine le_trans ?_ (tail (show K/F.q ≤ G by simp only [G]; linarith))
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hG3 hLk) hWs.le
    have h2 := slope_le f hs hl h1 hG3
    rw [div_mul_eq_mul_div, div_le_iff₀ hq] at h2
    linarith
  -- Fix an interval and a start after the event has been chosen.
  intro c d hc hd ha hb' q hl i hi
  have hq0 : 0 < q := hs0.trans_le hl
  have hqT : q ≤ T := by simp only [q]; linarith
  have hsT : s ≤ T := hl.trans hqT
  have hWq := f.W_pos hq0
  have hWT := f.W_mono hq0 hqT
  have hWT0 := f.W_pos hT0
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨low₁, up₁⟩ := use₁ a T D u s y X hu hD0 hs hsT
    ((mul_le_mul_of_nonneg_right (show E₁ ≤ E by simp only [E]; linarith) (zero_le_one.trans hLk)).trans hEs) slab
  obtain ⟨low₂, up₂⟩ := use₂ a T D u s y X hu hD0 hs hsT
    ((mul_le_mul_of_nonneg_right (show E₂ ≤ E by simp only [E]; linarith) (zero_le_one.trans hLk)).trans hEs) slab
  change Lower S F (V 0) ε (E₁*L^k) a T s y ((D + K*L^k) * S.W T) X at low₁
  change Upper S F (V 0) ε (E₁*L^k) a T s y ((D + K*L^k) * S.W T) X at up₁
  change Lower S F (V 0) ε (E₂*L^k) a T s y ((D + c₂*E₁*L^k) * S.W T) X at low₂
  change Upper S F (V 0) ε (E₂*L^k) a T s y ((D + c₂*E₁*L^k) * S.W T) X at up₂
  have range : ∀ p : History, p.start = i → |(p.finish:ℝ)-p.start| ≤ K*S.W q →
      Near X c d (V 0) (K*S.B s) p → RangeCost S (V 0) s (A*L^k') p := by
    intro p hpi hdif h
    have hac := h.1
    obtain ⟨hp, hpc, hpd⟩ := hac
    have hdur : p.duration = q := by simp only [History.duration, hpc, hpd, q]
    have hstart : |(p.start:ℝ)-y| ≤ D * S.W T := by rw [hpi]; exact hi
    have hBs : S.B s ≤ S.B q := f.mono (mem_Ioi.mpr hs0) (mem_Ioi.mpr hq0) hl
    have he₁ : 1 ≤ E₁*L^k := one_le_mul_of_one_le_of_one_le hE₁ hLk
    have hstart' := hstart.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show 0 ≤ K*L^k by positivity)) hWT0.le)
    have h1 := pair_cost f g (by linarith : ε ≤ 1) he₁ hs hK0 up₁ hc hd ha hb' hl
      (poly q hl) (cone hl) hstart' (mul_le_mul_of_nonneg_left hBs hK0) hdif h
    change cost (V 0) p ≤ c₁ * (E₁*L^k) * S.B q at h1
    have widen {z w : ℝ} (hw : 0 ≤ w) (hz : |z - p.start| ≤ w * S.W q) :
        |z - y| ≤ (D + w) * S.W T := by
      calc |z - y| ≤ |z - p.start| + |(p.start:ℝ) - y| := abs_sub_le _ _ _
        _ ≤ w * S.W T + D * S.W T :=
          add_le_add (hz.trans (mul_le_mul_of_nonneg_left hWT hw)) hstart
        _ = _ := by ring
    have hfin := widen (w := K*L^k) (by positivity)
      (hdif.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK0 hLk) hWq.le))
    have h3 : ∀ b, p.On none b → |(p.site b:ℝ)-p.start| ≤ c₂*(E₁*L^k) * S.W q := by
      intro b hb
      have := confine_all (G := c₁) f g hε2 he₁ hs hcut low₁ hp (by rw [hpc]; exact ha)
        (by rw [hpd]; exact hb') (by rw [hdur]; exact hl) (by rw [hdur]; exact linear q hl)
        hstart' hfin hc₁ (by rw [hdur]; exact h1) hb
      rw [hdur] at this
      exact this
    have hEp : E₁*L^k ≤ E*L^k := by gcongr; simp only [E]; linarith
    have hE2 : E₂*L^k ≤ E*L^k := by gcongr; simp only [E]; linarith
    have env : Env S F V B₀ J ε (E*L^k) (K*S.B s) s a T y
        ((D + c₂*E₁*L^k) * S.W T) X p :=
      { phys := f, shape := g, even := even, eps := hε, jump := hJ, small := small
        one := one_le_mul_of_one_le_of_one_le hE hLk
        base := hs, linear := linear, cut := hcut
        lower := low₂.mono f hs0 hE2
        upper := up₂.mono f hs0 hE2
        valid := hp
        left := by rw [hpc]; exact ha
        right := by rw [hpd]; exact hb'
        near := fun b hb => by rw [mul_assoc c₂]; exact widen (by positivity) (h3 b hb)
        slack := mul_nonneg hK0 (f.pos s hs0).le
        best := by
          intro r hr
          rw [hpc, hpd] at hr
          exact h.2 r hr.1 hr.2.1 hr.2.2 }
    have full : ∀ a b, p.On none a → p.On none b →
        |disp p a b| ≤ Y*(E*L^k) * S.W p.duration := by
      intro a b ha hb
      have e : disp p a b = ((p.site b:ℝ)-p.start) - ((p.site a:ℝ)-p.start) := by
        simp only [disp]; ring
      rw [e, hdur]
      refine (abs_sub _ _).trans ?_
      have h4 := add_le_add (h3 b hb) (h3 a ha)
      refine h4.trans ?_
      have h5 : 2*c₂ ≤ Y := by
        have : 0 ≤ 4*F.C*(4+K)*J := by positivity
        simp only [Y]; linarith
      calc _ = (2*c₂)*(E₁*L^k) * S.W q := by ring
        _ ≤ _ := by gcongr
    have hYt : Y*(E*L^k)/F.δ * S.W s ≤ s := by
      refine le_trans (le_of_eq ?_) (tail (show Y*E/F.δ ≤ G by simp only [G]; linarith))
      ring
    have hZt : Z*(E*L^k)/F.q * S.W s ≤ s := by
      refine le_trans (le_of_eq ?_) (tail (show Z*E/F.q ≤ G by simp only [G]; linarith))
      ring
    have bound : ∀ a b, p.On none a → p.On none b → a ≤ b → s ≤ time b - time a →
        |disp p a b| ≤ Z*(E*L^k) * S.W (time b - time a) := by
      intro a b ha hb hab hlen
      have := env.descend hB hr hK0 le_rfl (Y := Y*(E*L^k))
        (mul_le_mul_of_nonneg_right (by simp only [Y]; linarith) (by positivity)) full hYt ha hb hab hlen
      simpa only [Z, mul_assoc] using this
    have fin := conclude env hK0 le_rfl hZ poly hZt bound
    have e : 2*(1 + F.C*(2*(2*F.C*(1+Z)^F.m + 3 + K))) * (E*L^k)^(F.m+1) = A*L^k' := by
      simp only [A, k', mul_pow, ← pow_mul]; ring
    rwa [e] at fin
  intro p hpi hdif h a b ha hb hab _ hs'
  obtain ⟨h1, h2⟩ := range p hpi hdif h a b ha hb hab hs'
  have h3 : A*L^k' ≤ (C+Q+E+|t₁|+A)*L^k' := by
    gcongr; linarith [abs_nonneg t₁]
  have hh := hs0.trans_le hs'
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right h3 (f.pos _ hh).le),
    fun c d hc hd h4 h5 => (h2 c d hc hd h4 h5).trans
      (mul_le_mul_of_nonneg_right h3 (f.W_pos hh).le)⟩

end TetrominoDeposition.Sh.PanelLayers
