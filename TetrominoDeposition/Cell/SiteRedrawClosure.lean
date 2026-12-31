/-
Le Chen. Site redraw proof, the closure: the pieces of the exceptional event, one for each
entry and each largest failed level, and SiteRedraw from the range cover. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SiteRedrawTarget
public import TetrominoDeposition.Cell.SiteRedrawLevels
public import TetrominoDeposition.Cell.SiteRedrawNumbers
public import TetrominoDeposition.Cell.RedrawClosure

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open SpatialTest BoxRedraw IncrementSupply Redraw FixedCount

open scoped Classical ENNReal

universe u

/-! ### Slots, levels and the allowance -/

/-- At most n indices, listed in n slots. -/
lemma slots_exist {I : Set ℕ} {n : ℕ} (h : I.encard ≤ (n : ℕ∞)) :
    ∃ g : Fin n → Option ℕ, (∀ q k, g q = some k → k ∈ I) ∧ ∀ k ∈ I, ∃ q, g q = some k := by
  have fin : I.Finite := finite_of_encard_le_coe h
  have card : fin.toFinset.toList.length ≤ n := by
    rw [Finset.length_toList]
    rw [fin.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h
  refine ⟨fun q => fin.toFinset.toList[(q : ℕ)]?,fun q k hq => ?_,fun k hk => ?_⟩
  · exact fin.mem_toFinset.1 (Finset.mem_toList.1 (List.mem_of_getElem? hq))
  · obtain ⟨a,ha⟩ := List.mem_iff_getElem?.1 (Finset.mem_toList.2 (fin.mem_toFinset.2 hk))
    obtain ⟨ha',-⟩ := List.getElem?_eq_some_iff.1 ha
    exact ⟨⟨a,ha'.trans_le card⟩,ha⟩

lemma largest_level {β : Type*} {Φ : ℕ → Set β} {x : β} (h₀ : x ∈ Φ 0) {J₀ : ℕ}
    (h : ∀ J, J₀ ≤ J → x ∉ Φ J) : ∃ J, x ∈ Φ J ∧ ∀ J', J < J' → x ∉ Φ J' := by
  refine ⟨Nat.findGreatest (fun J => x ∈ Φ J) J₀,
    Nat.findGreatest_spec (P := fun J => x ∈ Φ J) (Nat.zero_le J₀) h₀,fun J' hJ' => ?_⟩
  by_cases g : J' ≤ J₀
  · exact Nat.findGreatest_is_greatest hJ' g
  · exact h J' (not_le.1 g).le

lemma siteWeight_mono {G : Set ClockField} {p s t : Time} {y i : ℤ} {h h' : ℝ} (hh : h ≤ h')
    (l d j : ℕ) (x : ClockField) :
    siteWeight G p s t y i h l d j x ≤ siteWeight G p s t y i h' l d j x := by
  by_cases hx : x ∈ siteGate G p s t y i h l
  · have hx' : x ∈ siteGate G p s t y i h' l := by
      obtain ⟨hG,k,hk,hik⟩ := hx
      exact ⟨hG,k,siteSet_mono hh hk,hik⟩
    have c : siteCount x s t y h ≤ siteCount x s t y h' :=
      ENat.toENNReal_le.2 (encard_le_encard (siteSet_mono hh))
    rw [siteWeight, siteWeight, indicator_of_mem hx, indicator_of_mem hx']
    gcongr
  · rw [siteWeight, indicator_of_notMem hx]
    exact zero_le

/-- The chances of a level as one real number. -/
lemma ofReal_site_level (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (J : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ j e, 0 ≤ f j e) :
    5 * ((J+2 : ℕ) : ℝ≥0∞) * ((n:ℝ≥0∞) * ENNReal.ofReal x) +
        ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), ENNReal.ofReal (f j e) =
      ENNReal.ofReal (5 * ((J+2 : ℕ) : ℝ) * ((n:ℝ) * x) +
        ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), f j e) := by
  have h₁ : (0:ℝ) ≤ 5 * ((J+2 : ℕ) : ℝ) * ((n:ℝ) * x) := by positivity
  have h₂ : (0:ℝ) ≤ ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), f j e :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun e _ => hf j e
  have e₁ : ENNReal.ofReal (5 * ((J+2 : ℕ) : ℝ) * ((n:ℝ) * x)) =
      5 * ((J+2 : ℕ) : ℝ≥0∞) * ((n:ℝ≥0∞) * ENNReal.ofReal x) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]
  have e₂ : ENNReal.ofReal (∑ j ∈ Finset.range J,
      ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), f j e) =
      ∑ j ∈ Finset.range J, ∑ e ∈ Finset.Ico (9*(J-1-j)) (9*(J-j)), ENNReal.ofReal (f j e) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun e _ => hf j e]
    exact Finset.sum_congr rfl fun j _ => ENNReal.ofReal_sum_of_nonneg fun e _ => hf j e
  rw [ENNReal.ofReal_add h₁ h₂, e₁, e₂]

lemma lvX_eq (om : ℝ) (l : ℕ) : lvX om l = ((2:ℝ)^l)^(1-om) := by
  rw [lvX, Real.rpow_mul zero_le_two, Real.rpow_natCast]

/-- The cost of a local failure before the observation, from the range cover. -/
theorem siteRedraw_of_range (α : unitInterval) (hR : RangeCover.{u} α) : SiteRedraw.{u} α := by
  intro om hom hom1 c₀ K c Q hc₀ hK hc hQ
  obtain ⟨Cr,cr,hCr,hcr,hRange⟩ := hR om hom hom1
  obtain ⟨C₃,c₃,hC₃,hc₃,hlev⟩ := site_level_chance hom hom1 hK hCr hcr
  have hC₄ : 0 < max C₃ K := lt_max_of_lt_left hC₃
  have hc₄ : 0 < min c₃ c := lt_min hc₃ hc
  have hc₀' : 0 < 1/c₀ := one_div_pos.2 hc₀
  have hD : 1 ≤ 1/c₀ + 2540*K := by linarith
  set D := 1/c₀ + 2540*K with hDdef
  have hP : 0 ≤ 450 * K * (K + 512 * D^Q) := by positivity
  let A : ℝ := 1 + 2 * max C₃ K + 2*K + 450 * K * (K + 512 * D^Q) + Q
  have hA : A = 1 + 2 * max C₃ K + 2*K + 450 * K * (K + 512 * D^Q) + Q := rfl
  refine ⟨A,D,min c₃ c,by linarith,hD,hc₄,?_⟩
  intro Ω _ μ _ N M hm t r s hsr hrt y i h hh hrs lev u z F hTL U Z m
  obtain ⟨hk,hcount⟩ := hTL
  have hst := hsr.trans hrt
  have hH : 0 ≤ h^Q := Real.rpow_nonneg (by linarith) _
  have hρ : ∀ k, 1 ≤ K * 2^(lev k) :=
    fun k => one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ one_le_two)
  have htop : ∀ k, ((r - u k : Time) : ℝ) - s ≤ h^Q := by
    intro k
    have : ((r - u k : Time) : ℝ) ≤ r := NNReal.coe_le_coe.2 tsub_le_self
    linarith
  choose m₀ hm₁ hm₂ using fun k => reach_level (hρ k) hH
  choose Φ hΦ0 hΦm hΦp hmain using fun k =>
    site_levels hm hRange ((tsub_le_self : r - u k ≤ r).trans hrt) hst y i h (i + z k) (hρ k)
      (m₀ k) ((htop k).trans (hm₁ k)) (hk k).2.2.1
  -- the chance of each level
  have cmp : ∀ (C' c' X : ℝ), C' ≤ max C₃ K → min c₃ c ≤ c' → 0 ≤ X →
      C' * Real.exp (-(c' * X)) ≤ max C₃ K * Real.exp (-(min c₃ c * X)) := by
    intro C' c' X h₁ h₂ hX
    have h₃ : Real.exp (-(c' * X)) ≤ Real.exp (-(min c₃ c * X)) :=
      Real.exp_le_exp.2 (by nlinarith)
    exact mul_le_mul h₁ h₃ (Real.exp_pos _).le hC₄.le
  have pJ : ∀ k J, μ {w | clocksOf N M w ∈ Φ k J} ≤
      ENNReal.ofReal (max C₃ K * Real.exp (-(min c₃ c * lvX om (lev k + 9*J)))) := by
    intro k J
    cases J with
    | zero =>
      rw [hΦ0, Nat.mul_zero, Nat.add_zero]
      have := lvX_one hom1 (lev k)
      exact (hk k).2.2.2.trans (ENNReal.ofReal_le_ofReal
        (cmp K c (lvX om (lev k)) (le_max_right _ _) (min_le_right _ _) (by linarith)))
    | succ J =>
      have := lvX_one hom1 (lev k + 9*(J+1))
      refine (hΦp k J).trans ((ofReal_site_level _ (Real.exp_pos _).le J
        (fun j e => Cr * Real.exp (-(cr * ((2:ℝ)^e * lvWide (K * 2^(lev k)) j)^(1-om))))
        (fun j e => (mul_pos hCr (Real.exp_pos _)).le)).le.trans
        (ENNReal.ofReal_le_ofReal ((hlev (i + z k) (lev k) J).trans
          (cmp C₃ c₃ _ (le_max_left _ _) (min_le_left _ _) (by linarith)))))
  have fin : ∀ᵐ w ∂μ, ∀ k, ∃ J₀, ∀ J, J₀ ≤ J → clocksOf N M w ∉ Φ k J := by
    rw [ae_all_iff]
    intro k
    have sm : Summable fun J : ℕ =>
        max C₃ K * Real.exp (-(min c₃ c * lvX om (lev k + 9*J))) :=
      (lvX_summable hom1 hc₄ (lev k)).mul_left _
    have hs : ∑' J, μ {w | clocksOf N M w ∈ Φ k J} ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((tsum_le_tsum (pJ k)).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun J => (mul_pos hC₄ (Real.exp_pos _)).le) sm).symm)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_limsup_atTop_eq_zero hs)] with w hw
    rw [mem_limsup_iff_frequently_mem, not_frequently, eventually_atTop] at hw
    exact hw
  have same : ∀ᵐ w ∂μ, siteSet (clocksOf N M w) s t y h = U h w := by
    filter_upwards [search_event hm.1] with w hw
    exact field_siteSet hw.1 hst (M w) y h
  have allow : ∀ k J, h + lvLoss (K * 2^(lev k)) J ≤ D * 2^(lev k + 9*J) := by
    intro k J
    have h₁ := lvLoss_le (hρ k) J
    rw [lvRad_pow] at h₁
    have h₂ : (2:ℝ)^(lev k) ≤ 2^(lev k + 9*J) := pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)
    have h₃ : h ≤ (2:ℝ)^(lev k + 9*J) / c₀ := by
      rw [le_div_iff₀ hc₀]; linarith [(hk k).1, mul_comm c₀ h]
    calc _ ≤ (2:ℝ)^(lev k + 9*J) / c₀ + 2540 * (K * 2^(lev k + 9*J)) := add_le_add h₃ h₁
      _ = _ := by rw [hDdef]; ring
  -- the slots of a level
  have hslot : ∀ l : ℕ, ∃ g : Fin (FixedCount.budget A ((2:ℝ)^l)) → Option ℕ,
      (∀ q k, g q = some k → k ∈ {k | lev k ≤ l}) ∧ ∀ k ∈ {k | lev k ≤ l}, ∃ q, g q = some k := by
    intro l
    refine slots_exist ?_
    have e : {k | lev k ≤ l} = {k | lev k ≤ l ∧ (fun _ _ => 0 : ClockField) ∈ (univ : Set ClockField)} := by
      ext k; simp only [mem_ofPred_eq, mem_univ, and_true]
    rw [e]
    exact (encard_levels (G := fun _ => univ) (hcount _) l).trans
      (Nat.cast_le.2 (slots_budget hK (by linarith) (by linarith) l))
  choose g hg₁ hg₂ using hslot
  let T : ℕ → ℕ → Set ClockField := fun k J => {x | i ∈ siteSet x s t y h} ∩ F k ∩
    (Φ k J ∩ {x | ∀ J', J < J' → x ∉ Φ k J'})
  have hT : ∀ k J, MeasurableSet (T k J) := by
    intro k J
    have e : {x : ClockField | ∀ J', J < J' → x ∉ Φ k J'} = ⋂ J', ⋂ _ : J < J', (Φ k J')ᶜ := by
      ext x; simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    refine ((siteSet_set s t y h i).inter (IsLocal.measurableSet (hk k).2.2.1)).inter
      ((hΦm k J).inter ?_)
    rw [e]
    exact MeasurableSet.iInter fun J' => MeasurableSet.iInter fun _ => (hΦm k J').compl
  let S : (l : ℕ) → Fin (FixedCount.budget A ((2:ℝ)^l)) → Set Ω := fun l q =>
    ⋃ k, ⋃ J, {_w | g l q = some k ∧ lev k + 9*J = l} ∩ {w | clocksOf N M w ∈ T k J}
  refine ⟨S,fun l q => ?_,?_,?_⟩
  · exact (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun J =>
      (MeasurableSet.const _).inter (clocks_meas hm (hT k J))).nullMeasurableSet
  · filter_upwards [fin, same] with w hw e
    constructor
    · rintro ⟨hi,k,-,hF⟩
      obtain ⟨J₀,hJ₀⟩ := hw k
      have h0 : clocksOf N M w ∈ Φ k 0 := by rw [hΦ0]; exact hF
      obtain ⟨J,hJ,hJ'⟩ := largest_level h0 hJ₀
      obtain ⟨q,hq⟩ := hg₂ (lev k + 9*J) k (Nat.le_add_right _ _)
      have loss : 0 ≤ lvLoss (K * 2^(lev k)) J := by unfold lvLoss; positivity
      refine ⟨lev k + 9*J,by linarith [allow k J],q,mem_iUnion.2 ⟨k,mem_iUnion.2 ⟨J,⟨hq,rfl⟩,
        ⟨?_,hF⟩,hJ,hJ'⟩⟩⟩
      change i ∈ siteSet (clocksOf N M w) s t y h
      rw [e]; exact hi
    · rintro ⟨l,-,q,hw⟩
      obtain ⟨k,hw⟩ := mem_iUnion.1 hw
      obtain ⟨J,-,⟨hi,hF⟩,-⟩ := mem_iUnion.1 hw
      refine ⟨?_,k,mem_univ _,hF⟩
      rw [← e]; exact hi
  · intro p hrp G hG j l hl q
    rcases em (∃ k J, g l q = some k ∧ lev k + 9*J = l) with ⟨k,J,hq,rfl⟩ | no
    · have sub : S (lev k + 9*J) q ⊆ {w | clocksOf N M w ∈ T k J} := by
        intro w hw
        obtain ⟨k',hw⟩ := mem_iUnion.1 hw
        obtain ⟨J',⟨hq',e⟩,hw⟩ := mem_iUnion.1 hw
        obtain rfl : k = k' := Option.some.inj (hq.symm.trans hq')
        obtain rfl : J = J' := by omega
        exact hw
      have loss : 0 ≤ lvLoss (K * 2^(lev k)) J := by unfold lvLoss; positivity
      obtain ⟨b₁,b₂⟩ := near_budget (A := A) hK hD hQ hh (by linarith) (by linarith) (i + z k)
        (J := J) (by linarith [allow k J]) (hm₂ k)
      have s₁ : FixedCount.charge μ (gate N M p G ∩ S (lev k + 9*J) q) (Z h) 0 j ≤
          ∫⁻ w, (Φ k J ∩ {x | ∀ J', J < J' → x ∉ Φ k J'}).indicator
            (siteWeight G p s t y i h 0 0 j) (clocksOf N M w) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [weight_ae (p := p) (G := G) (y := y) (i := i) (h := h) (l := 0) (d := 0)
          (j := j) hm hst, same] with w e e'
        rcases em (w ∈ gate N M p G ∩ S (lev k + 9*J) q) with g₀ | g₀
        · obtain ⟨⟨hi,-⟩,hΦ⟩ := sub g₀.2
          have hi' : i ∈ U h w := by rw [← e']; exact hi
          have g₁ : w ∈ gate N M p G ∩ {w | ∃ k ∈ FixedCount.sites (N w) (marks (M w)) t s y h,
              |i - k| ≤ ((0:ℕ):ℤ)} := ⟨g₀.1,i,hi',by simp⟩
          rw [indicator_of_mem g₀, indicator_of_mem hΦ, ← e, indicator_of_mem g₁]
        · rw [indicator_of_notMem g₀]
          exact zero_le
      have s₂ : ∫⁻ w, siteWeight G p s t y i (h + lvLoss (K * 2^(lev k)) J)
            (FixedCount.budget A ((2:ℝ)^(lev k + 9*J))) (FixedCount.budget A ((2:ℝ)^(lev k + 9*J))) j (clocksOf N M w) ∂μ ≤
          FixedCount.charge μ (gate N M p G ∩ {w | ∃ a ∈ U (D * 2^(lev k + 9*J)) w,
            |i - a| ≤ (m (lev k + 9*J) : ℤ)}) (Z (D * 2^(lev k + 9*J))) (m (lev k + 9*J)) j :=
        (lintegral_mono fun w => siteWeight_mono (allow k J) _ _ j _).trans_eq
          (charge_weight hm hst).symm
      have num : (2:ℝ≥0∞) * ENNReal.ofReal
            (max C₃ K * Real.exp (-(min c₃ c * lvX om (lev k + 9*J)))) ≤
          ENNReal.ofReal (A * Real.exp (-(min c₃ c) * ((2:ℝ)^(lev k + 9*J))^(1-om))) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← lvX_eq, neg_mul,
          ← mul_assoc]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
      refine s₁.trans ((hmain k J p (tsub_le_self.trans hrp) G hG j _ b₁ b₂).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul' ((mul_le_mul' le_rfl (pJ k J)).trans num) s₂
    · have e : gate N M p G ∩ S l q = ∅ := by
        refine eq_empty_of_forall_notMem fun w hw => ?_
        obtain ⟨k,hw⟩ := mem_iUnion.1 hw.2
        obtain ⟨J,hq,-⟩ := mem_iUnion.1 hw
        exact no ⟨k,J,hq⟩
      rw [e, FixedCount.charge]
      simp only [indicator_empty, lintegral_zero, zero_le]

end Competition

universe u

/-- The statement SiteRedrawSupply. -/
theorem siteRedrawSupply : SiteRedrawSupply.{u} :=
  fun α _ hR => Competition.siteRedraw_of_range α hR

end TetrominoDeposition.Cell
