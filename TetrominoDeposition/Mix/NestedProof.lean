/-
Le Chen. L:mix-a49, the proof of `UniformNestedPowers` from the ratios of the scale, E:mix-54
and L:mix-nesting. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.NestedRun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Nested

open Ages (Diagram)
open Cell (AxisZ)
open Shells Shells.Variables

universe v

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- The ratio bounds of the scale from the age t₂ on. -/
def Ratios (X : Diagram S) (b R t₂ : ℝ) : Prop :=
  ∀ r t A B : ℝ, t₂ ≤ r → r ≤ t → IsScale X r A → IsScale X t B →
    B / A ≤ R * (t / r) ^ b ∧ B / A ≤ Real.sqrt (t / r)

/-- The natural velocity A² / T goes down as a power of T. -/
lemma velocity_le {b R t₂ rs T A B : ℝ} (hrat : Ratios X b R t₂) (hrs : t₂ ≤ rs) (h0 : 0 < rs)
    (hT : rs ≤ T) (hA : IsScale X rs A) (hB : IsScale X T B) :
    B ^ 2 / T ≤ A ^ 2 / rs * (R ^ 2 * (rs / T) ^ (1 - 2 * b)) := by
  have hT0 : 0 < T := by linarith
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA.1
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB.1
  have h1 := (hrat rs T A B hrs hT hA hB).1
  have h2 : (B / A) ^ 2 ≤ (R * (T / rs) ^ b) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have hq : 0 < rs / T := by positivity
  have h3 : ((T / rs) ^ b) ^ 2 * (rs / T) = (rs / T) ^ (1 - 2 * b) := by
    rw [← inv_div rs T, Real.inv_rpow hq.le, ← Real.rpow_neg hq.le, ← Real.rpow_two,
      ← Real.rpow_mul hq.le]
    nth_rewrite 2 [← Real.rpow_one (rs / T)]
    rw [← Real.rpow_add hq]
    congr 1; ring
  calc B ^ 2 / T = A ^ 2 / rs * ((B / A) ^ 2 * (rs / T)) := by field_simp
    _ ≤ A ^ 2 / rs * ((R * (T / rs) ^ b) ^ 2 * (rs / T)) := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc, h3]

/-- The visit radius at the scale r, seen at the scale T. -/
lemma visit_le {b R t₂ κ Z r T A B K : ℝ} (hrat : Ratios X b R t₂) (hκ : 0 < κ) (hZ : 1 ≤ Z)
    (hK : 0 ≤ K) (hT : t₂ ≤ T) (hr0 : 0 < r) (hT0 : 0 < T) (hA : IsScale X r A)
    (hB : IsScale X T B) :
    1 + K * A ^ 2 / B ^ 2 ≤ (1 + K) * Real.exp (shellAllowance κ Z r T / κ) := by
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA.1
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB.1
  have hV : 0 ≤ shellAllowance κ Z r T / κ :=
    div_nonneg (zero_le_one.trans (budget_one hκ.le hZ hr0 hT0)) hκ.le
  have he : 1 ≤ Real.exp (shellAllowance κ Z r T / κ) := Real.one_le_exp hV
  have h : A ^ 2 / B ^ 2 ≤ Real.exp (shellAllowance κ Z r T / κ) := by
    rcases le_total r T with h | h
    · refine le_trans ((div_le_one (by positivity)).2 ?_) he
      exact pow_le_pow_left₀ hA0.le (scale_le hr0.le h hA hB) 2
    · refine le_trans ?_ (ratio_exp hκ hZ hr0 hT0)
      have h1 := pow_le_pow_left₀ (by positivity) (hrat T r B A hT h hB hA).2 2
      rwa [Real.sq_sqrt (by positivity), div_pow] at h1
  calc 1 + K * A ^ 2 / B ^ 2 = 1 + K * (A ^ 2 / B ^ 2) := by ring
    _ ≤ Real.exp (shellAllowance κ Z r T / κ) + K * Real.exp (shellAllowance κ Z r T / κ) :=
        add_le_add he (mul_le_mul_of_nonneg_left h hK)
    _ = _ := by ring

/-- A longer interval around a window is in the window with the factor W + 1. -/
lemma window_grow {a b d e : Layer} {W T r : ℝ} (hW : 0 ≤ W) (h : InWindow X W T r a b)
    (h₁ : d ≤ a) (h₂ : b ≤ e) (h₃ : a ≤ b) (hT : T = ageBetween X a b) :
    InWindow X (W + 1) (ageBetween X d e) r d e := by
  obtain ⟨g₁, g₂, -⟩ := h
  have hα := X.pos.le
  have t₁ := mul_le_mul_of_nonneg_left (time_mono h₁) hα
  have t₂ := mul_le_mul_of_nonneg_left (time_mono h₂) hα
  have t₃ := mul_le_mul_of_nonneg_left (time_mono h₃) hα
  have e₁ : ageBetween X a b = X.α * time b - X.α * time a := mul_sub _ _ _
  have e₂ : ageBetween X d e = X.α * time e - X.α * time d := mul_sub _ _ _
  have hTT : T ≤ ageBetween X d e := by rw [hT, e₁, e₂]; linarith
  have hm : W * max T r ≤ W * max (ageBetween X d e) r :=
    mul_le_mul_of_nonneg_left (max_le_max hTT le_rfl) hW
  have hm' : ageBetween X d e ≤ max (ageBetween X d e) r := le_max_left _ _
  have h0 : 0 ≤ ageBetween X d e := by rw [e₂]; linarith
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith [mul_nonneg hW h0]

/-- **L:mix-a49** with the exponent k m of the cost. -/
theorem nestedPowers (hratio : UniformPowerRatio.{v}) (hlines : UniformSupportLines.{v})
    (hnest : UniformNesting.{v}) : UniformNestedPowers.{v} := by
  obtain ⟨B₀, C₁, t₁, m, hB₀, hC₁, ht₁, hm, hok⟩ := shape_ok hlines
  obtain ⟨_, b, R, t₂, _, _, hb, hR, ht₂, hrat⟩ := hratio
  obtain ⟨γ, t₃, hγ, ht₃, hnest⟩ := hnest
  obtain ⟨J, hJ, hJ4⟩ := ratio_choice B₀ R hb
  have hJ0 : 0 < J := by linarith
  have hε₀ : 1 / (40 * J) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨1 / (40 * J), max t₁ (max t₂ t₃), m, by positivity, hε₀, ht₁.trans (le_max_left _ _),
    hm, ?_⟩
  intro t₀ ε rs C G₀ k ht₀ hε hε' hrs₀ hrs hC hG₀ hk ξ P hξ hξP
  have hrs₁ : t₁ ≤ rs := (le_max_left _ _).trans hrs
  have hrs₂ : t₂ ≤ rs := (le_max_left _ _).trans ((le_max_right _ _).trans hrs)
  have hrs₃ : t₃ ≤ rs := (le_max_right _ _).trans ((le_max_right _ _).trans hrs)
  have hrs1 : 1 ≤ rs := ht₁.trans hrs₁
  have hε4 : ε < 1 / 4 := lt_of_le_of_lt hε' hε₀
  obtain ⟨κ₁, hκ₁, hnest⟩ := hnest t₀ ε rs C G₀ k ht₀ hε hε4 hrs₀ hrs₃ hC hG₀ hk ξ P hξ hξP
  obtain ⟨κ₂, hκ₂, hJκ⟩ := small_power hJ k
  have hP : 0 < P := hξ.trans hξP
  have hδ : 0 < 1 - 2 * b := by linarith
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  let κ₃ := (1 - 2 * b) * ξ / (4 * (k * P))
  have hκ₃ : 0 < κ₃ := by positivity
  refine ⟨min κ₁ (min κ₂ κ₃), by positivity, fun κ W hκ hκ' hW => ?_⟩
  obtain ⟨M, f, hM, hf, hnest⟩ := hnest κ (W + 1) hκ (hκ'.trans (min_le_left _ _)) (by linarith)
  obtain ⟨D, hD, hlog⟩ := range_log hM hf hC₁ hκ m k
  obtain ⟨c, hc, habs⟩ := absorb_log k
  let H : ℝ → ℝ := fun K => 15 * C₁ * M * J * (2 * D * (1 + K)) ^ k
  let G : ℝ → ℝ := fun K => K + 3 * (c * (1 + H K) ^ 2)
  let G₂ : ℝ → ℝ := fun K => 3 / 2 * (B₀ * G K + c * (1 + H K) ^ 2)
  let Q : ℝ → ℝ := fun K =>
    2 * C₁ * (1 + G₂ K) ^ m + M * (2 * D * (1 + K)) ^ k * (G₂ K + 4 * c) + 1
  have hH0 : ∀ K, 1 ≤ K → 0 ≤ H K := fun K hK => by simp only [H]; positivity
  have hG0 : ∀ K, 1 ≤ K → 1 ≤ G K := fun K hK => by
    have : 0 ≤ c * (1 + H K) ^ 2 := by positivity
    simp only [G]; linarith
  have hG₂0 : ∀ K, 1 ≤ K → 1 ≤ G₂ K := fun K hK => by
    have h1 : 0 ≤ c * (1 + H K) ^ 2 := by positivity
    have h2 := hG0 K hK
    simp only [G₂]; nlinarith
  have hQ0 : ∀ K, 1 ≤ K → 0 ≤ Q K := fun K hK => by
    have := hG₂0 K hK
    simp only [Q]; positivity
  -- all bounds are polynomials in K
  have pS : Poly fun K => (2 * D * (1 + K)) ^ k :=
    ((Poly.const (2 * D)).mul ((Poly.const 1).add Poly.id) fun K hK => by linarith).pow
      (fun K hK => by positivity) k
  have pS0 : ∀ K : ℝ, 1 ≤ K → 0 ≤ (2 * D * (1 + K)) ^ k := fun K hK => by positivity
  have pH : Poly H := (Poly.const (15 * C₁ * M * J)).mul pS pS0
  have pE : Poly fun K => c * (1 + H K) ^ 2 :=
    (Poly.const c).mul (((Poly.const 1).add pH).pow (fun K hK => by linarith [hH0 K hK]) 2)
      fun K _ => sq_nonneg _
  have pE0 : ∀ K : ℝ, 1 ≤ K → 0 ≤ c * (1 + H K) ^ 2 := fun K _ => by positivity
  have pG : Poly G := Poly.id.add ((Poly.const 3).mul pE pE0)
  have pG₂ : Poly G₂ := (Poly.const (3 / 2)).mul
    (((Poly.const B₀).mul pG fun K hK => by linarith [hG0 K hK]).add pE) fun K hK => by
      have := pE0 K hK
      have := hG0 K hK
      positivity
  have pQ : Poly Q := (((Poly.const (2 * C₁)).mul (((Poly.const 1).add pG₂).pow
    (fun K hK => by linarith [hG₂0 K hK]) m) fun K hK => by
      have := hG₂0 K hK
      positivity).add (((Poly.const M).mul pS pS0).mul (pG₂.add (Poly.const (4 * c)))
        fun K hK => by linarith [hG₂0 K hK])).add (Poly.const 1)
  obtain ⟨M', g, hM', hpoly⟩ := pG₂.add pQ
  refine ⟨M', g, hM', fun Z E K hZ hE hK => ?_⟩
  obtain ⟨n₁, hn₁, hnest⟩ := hnest Z E hZ hE
  have hκk : κ * k * P ≤ (1 - 2 * b) * ξ / 4 := by
    have h1 : κ ≤ κ₃ := hκ'.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc κ * k * P = κ * (k * P) := by ring
      _ ≤ κ₃ * (k * P) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by simp only [κ₃]; field_simp
  have hG₂K := hG₂0 K hK
  obtain ⟨n₂, hn₂, hvel⟩ := velocity_small (H := B₀ * G₂ K * R ^ 2) hδ hξ hξP hW hZ hrs1
    (by positivity) hκ hκk
  refine ⟨max n₁ n₂, hn₁.trans (le_max_left _ _), ?_⟩
  intro S _ X A hA qs lam hlam Y n r hn hr hr' hY plain o p a e np T₀ T hT₀ hT hw hstart B V
  have hn₁' : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂' : n₂ ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := by linarith
  have hnP : 0 < n ^ P := by positivity
  obtain ⟨hreg, hclear, hshell⟩ := hY
  have hcut : Cutting Y := (cuttingPlanarity Y hreg).1
  have hrat' : Ratios X b R t₂ := fun r t A B h₁ h₂ h₃ h₄ => (hrat S X r t A B h₁ h₂ h₃ h₄).2
  have hrsr : rs ≤ r := by
    have h1 : n ^ (ξ / 2) ≤ n ^ ξ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h2 : n ^ (ξ / 2) ≤ W * n ^ P :=
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans
        (le_mul_of_one_le_left hnP.le hW)
    exact (hvel n r _ hn₂' hr hr' le_rfl h2).1.trans (h1.trans hr)
  have hr0 : 0 < r := by linarith
  have hab : a ≤ e := by
    obtain ⟨c, -, h₁, h₂, -⟩ := np.visit
    exact h₁.trans h₂
  have hself : Around p o a e a e := ⟨np.start, np.finish, le_rfl, le_rfl⟩
  have hlen : ∀ s, ageBetween X a e ≤ s → s ≤ ageBetween X p.first p.last → rs ≤ s ∧
      B₀ * G₂ K * R ^ 2 * shellAllowance κ Z r s ^ k * (rs / s) ^ (1 - 2 * b) < 1 :=
    fun s h₁ h₂ => hvel n r s hn₂' hr hr' (hT.trans h₁) (h₂.trans hT₀)
  have hqs : 0 < qs := by
    have : 0 < A rs := lt_of_lt_of_le one_pos (hA rs hrs₀).1
    simp only [qs]; positivity
  -- the speed of a path whose displacement is within the bound
  have hspeed : ∀ s, ageBetween X a e ≤ s → s ≤ ageBetween X p.first p.last →
      B₀ * (G₂ K * shellAllowance κ Z r s ^ k * (A s ^ 2 / s)) < qs := fun s h₁ h₂ => by
    obtain ⟨hs, hsm⟩ := hlen s h₁ h₂
    have h3 := velocity_le hrat' hrs₂ (by linarith) hs (hA rs hrs₀) (hA s (hrs₀.trans hs))
    have hv := budget_one hκ.le hZ hr0 (by linarith : 0 < s)
    calc _ ≤ B₀ * (G₂ K * shellAllowance κ Z r s ^ k *
          (qs * (R ^ 2 * (rs / s) ^ (1 - 2 * b)))) := by gcongr
      _ = qs * (B₀ * G₂ K * R ^ 2 * shellAllowance κ Z r s ^ k * (rs / s) ^ (1 - 2 * b)) := by
        ring
      _ < qs * 1 := mul_lt_mul_of_pos_left hsm hqs
      _ = qs := mul_one _
  have hwidth : ∀ s, ageBetween X a e ≤ s → s ≤ ageBetween X p.first p.last →
      B₀ * (A s ^ 2 / s) < qs := fun s h₁ h₂ => by
    have hs := (hlen s h₁ h₂).1
    have hv := one_le_pow₀ (n := k) (budget_one hκ.le hZ hr0 (by linarith : 0 < s))
    have h1 : 1 ≤ G₂ K * shellAllowance κ Z r s ^ k := one_le_mul_of_one_le_of_one_le hG₂K hv
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by linarith)) (hspeed s h₁ h₂)
    exact le_mul_of_one_le_left (div_nonneg (sq_nonneg _) (by linarith)) h1
  have u : Run X Y plain o p a e A qs lam ε M f γ (W + 1) r (n ^ E) K B₀ C₁ t₁ κ D Z J c (H K)
      (G K) (G₂ K) m k :=
    { con := ⟨hok S X rs (A rs) lam hrs₁ (hA rs hrs₀) hlam, hlog, hε, hε4.le, hM, hf, hγ,
        by linarith, hB₀, hC₁, ht₁, hκ, hD, hK⟩
      cut := hcut
      valid := np.valid
      core := ⟨np.start, np.finish, hab⟩
      r_pos := hr0
      Z_one := hZ
      J_one := hJ
      eps := hε'
      c_one := hc
      H_eq := rfl
      G_eq := rfl
      G₂_eq := rfl
      absorb := habs
      small := hJκ κ hκ (hκ'.trans ((min_le_right _ _).trans (min_le_left _ _)))
      long := fun s h₁ h₂ => ⟨hrs₁.trans (hlen s h₁ h₂).1,
        hA s (hrs₀.trans (hlen s h₁ h₂).1), hwidth s h₁ h₂⟩
      pair := fun h s h₁ h₂ h₃ h₄ => by
        have hh := (hlen h h₁ (h₂.trans h₃)).1
        have hs := (hlen s (h₁.trans h₂) h₃).1
        have hh0 : 0 < h := by linarith
        have hs0 : 0 < s := by linarith
        have iA := hA h (hrs₀.trans hh)
        have iB := hA s (hrs₀.trans hs)
        have pA : 0 < A h := lt_of_lt_of_le one_pos iA.1
        have pB : 0 < A s := lt_of_lt_of_le one_pos iB.1
        obtain ⟨g₁, g₂⟩ := hrat' h s _ _ (hrs₂.trans hh) h₂ iA iB
        have hsJ : s / h ≤ J := (div_le_iff₀ hh0).2 h₄
        refine ⟨?_, ?_, fun he => ?_⟩
        · rw [← div_le_iff₀ pA]
          refine g₂.trans (Real.sqrt_le_iff.2 ⟨hJ0.le, hsJ.trans ?_⟩)
          nlinarith
        · have h5 := pow_le_pow_left₀ (by positivity) g₂ 2
          rw [Real.sq_sqrt (by positivity)] at h5
          calc h / s * (A s / A h) ^ 2 ≤ h / s * (s / h) := by gcongr
            _ = 1 := by field_simp
        · have e₁ : s / h = J := by rw [he]; field_simp
          have e₂ : h / s = 1 / J := by rw [he]; field_simp
          rw [e₁] at g₁
          have h5 := pow_le_pow_left₀ (by positivity) g₁ 2
          rw [e₂]
          refine le_trans ?_ hJ4
          gcongr
      stage := fun d e' h hs => by
        have h₁ := Run.age_le (X := X) h.lo h.hi
        have h₂ := Run.le_whole (X := X) h
        have hs' := (hlen _ h₁ h₂).1
        have hs0 : 0 < ageBetween X d e' := by linarith
        have iB := hA _ (hrs₀.trans hs')
        have pB : 0 < A (ageBetween X d e') := lt_of_lt_of_le one_pos iB.1
        obtain ⟨z, hz, hz₁, hz₂, hzK⟩ := np.visit
        exact
          { bound := hnest S X A hA lam hlam Y hreg hclear n r _ hn₁' hr hr' (hT.trans h₁)
              ((h₂.trans hT₀).trans (mul_le_mul_of_nonneg_right (by linarith) hnP.le)) hshell
            left := h.left
            right := h.right
            le := h.lo.trans (hab.trans h.hi)
            window := window_grow (by linarith) hw h.lo h.hi hab rfl
            length := rfl
            late := hrs₁.trans hs'
            scale := iB
            one_le := budget_one hκ.le hZ hr0 hs0
            width := hwidth _ h₁ h₂
            slow := by
              refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by linarith)) (hspeed _ h₁ h₂)
              calc _ = spread p d e' (A (ageBetween X d e')) *
                    (A (ageBetween X d e') ^ 2 / ageBetween X d e') := by
                    unfold spread; field_simp
                _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)
            visit := ⟨z, K * A r ^ 2, hz, h.lo.trans hz₁, hz₂.trans h.hi, hzK,
              visit_le hrat' hκ hZ (by linarith) (hrs₂.trans hs') hr0 hs0
                (hA r (hrs₀.trans hrsr)) iB⟩
            first := np.sites d h.left
            last := np.sites e' h.right
            least := np.least d e' h.left h.right h.lo h.hi } }
  have hle := Run.le_whole (X := X) hself
  have hsT := (hlen _ le_rfl hle).1
  have hs₀ := (hlen _ hle le_rfl).1
  have pT : 0 < A T := lt_of_lt_of_le one_pos (hA T (hrs₀.trans hsT)).1
  have pT₀ : 0 < A T₀ := lt_of_lt_of_le one_pos (hA T₀ (hrs₀.trans hs₀)).1
  have h₀ : spread p p.first p.last (A T₀) ≤ K * shellAllowance κ Z r T₀ ^ k := by
    unfold spread
    rw [div_le_iff₀ (by positivity), at_first np.valid]
    exact hstart
  have hd := u.displacement h₀
  have hcost := u.cost hm hd
  have hV : 1 ≤ V := budget_one hκ.le hZ hr0 (by linarith : 0 < ageBetween X a e)
  have hB := hpoly K hK
  have hBG : G₂ K ≤ B := by linarith [hQ0 K hK]
  have hBQ : Q K ≤ B := by linarith
  refine ⟨?_, hcost.trans ?_⟩
  · unfold spread at hd
    rw [div_le_iff₀ (by positivity)] at hd
    refine hd.trans ?_
    change G₂ K * V ^ k * A T ^ 2 ≤ _
    gcongr
  · change Q K * V ^ (k * m) * A T ≤ _
    gcongr

/-- The supply for L:mix-a49. The existence of the scale is not used. -/
theorem nestedPowerSupply : NestedPowerSupply.{v} := fun _ h₁ h₂ h₃ => nestedPowers h₁ h₂ h₃

end TetrominoDeposition.Mix.Nested
