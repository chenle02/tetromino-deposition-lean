/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.SafeBudget
public import TetrominoDeposition.Sh.AnchorCylinder.Wide
public import TetrominoDeposition.Sh.AnchorCloseTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

namespace Exit
open LocalPrice

variable {Q : Box} {k : ℕ} {i : Fin k} {J : Bool} {a b : Layer} {σ w v d h H ρ : ℝ}
  {S : Scales} {n : Counts} {p : History}

lemma raise_slack (hh : h ≤ H) (hp : competitive Q n J a b h p) :
    competitive Q n J a b H p := by
  obtain ⟨hp,hx,hy,z,M,hz,hm,he⟩ := hp
  exact ⟨hp,hx,hy,z,M,hz,hm,he.trans hh⟩

lemma clear_piece {K M : ℝ} {f m : Counts}
    (hr : 0 < Q.r) (hz : Active Q.d Q.r Q.b) (hk : 2400 < k)
    (hs : Splice n m f (start Q k i) (start Q k i + step Q k))
    (hg : n ∉ bad Q k v H (M*S.B (step Q k)))
    (hσ : σ*Q.B ≤ h) (hh : h ≤ H) (hw : (Q.D-1)*Q.W ≤ K*S.W (step Q k))
    (hc : M*S.B (step Q k) ≤ K*S.B (step Q k)) (hd : d ≤ w*Q.W)
    (hwide : ∀ p q,
      competitive Q n J (before (start Q k i)) (after (start Q k i + step Q k)) h p →
      competitive Q n J (before (start Q k i)) (after (start Q k i + step Q k)) h q →
        p.Close q none d)
    (hclose : ∀ p q : History,
      (path f (before (start Q k i)) (after (start Q k i + step Q k)) p ∧
        p.start ∈ siteWindow Q.b.2 (K*S.W (step Q k)) ∧ cost v p ≤ K*S.B (step Q k)) →
      (path f (before (start Q k i)) (after (start Q k i + step Q k)) q ∧
        q.start ∈ siteWindow Q.b.2 (K*S.W (step Q k)) ∧ cost v q ≤ K*S.B (step Q k)) →
      p.Close q none d → ¬ p.Apart q none) :
    ¬ PieceFail Q n σ w k (J,i) := by
  intro hf
  have hsafe := safe_of_mem hs.1 hg i
  obtain ⟨p,q,hp,hq,hbad⟩ := obstruction hr hz hk hs.1 hsafe.noExit hσ hd hf
  rw [last_eq] at hp hq hsafe
  have ht := (substrip (Q := Q) hr hz hk i).2.2.2.1
  have h₀ := hwide p q hp hq
  have he := hclose p q
    ⟨(hs.middle ht).mp hp.1,le_trans hp.2.1 hw,(hsafe.cheap (raise_slack hh hp)).trans hc⟩
    ⟨(hs.middle ht).mp hq.1,le_trans hq.2.1 hw,(hsafe.cheap (raise_slack hh hq)).trans hc⟩ h₀
  exact hbad.elim (fun h => h h₀) (fun h => he h.2)

variable {g : ℝ → ℝ} {l M : ℝ} {L : ℕ}

lemma slack_bound (hs : S.Physical g) (hm : 1 ≤ M) (hl : M ≤ L) (ht : S.t₀ ≤ l/M) :
    (L:ℝ)^(-(1:ℝ)/2)*S.B l ≤ S.B (l/M) := by
  have hm' := zero_lt_one.trans_le hm
  have hL := hm'.trans_le hl
  have hp := hs.t₀_pos.trans_le ht
  have ht' : 0 < l := by
    have hh := (lt_div_iff₀ hm').mp hp
    simpa only [zero_mul] using hh
  have hr := (hs.ratios _ _ ht (div_le_self ht'.le hm)).2.2
  rw [show l/(l/M) = M by field_simp] at hr
  rw [neg_div,Real.rpow_neg hL.le,← Real.sqrt_eq_rpow,inv_mul_le_iff₀ (by positivity)]
  exact ((div_le_iff₀ (hs.pos _ hp)).mp hr).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hl) (hs.pos _ hp).le)

end Exit

open LocalPrice

theorem inside (hA : AnchorCount.{u}) (hc : AnchorSlabCosts.{u})
    (hp : AnchorPairLayers.{u}) (hx : AnchorClose.{u})
    {S : Scales} {g : ℝ → ℝ} (hv : Cuts.Speed.{u} g) (hs : S.Physical g) : Inside.{u} S := by
  intro D τ w hD hτ hw
  obtain ⟨k,hk,M,hM,hsafe⟩ := Exit.safe_budget hc hv hs hD hτ
  have hkp : 0 < k := by omega
  have hkr : (0:ℝ) < k := by exact_mod_cast hkp
  let K := max M ((D-1)*k)
  have hK : 1 ≤ K := hM.trans (le_max_left _ _)
  let δ := τ/(4*k)/2
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ρ,hρ,hw',hclose⟩ := hx g S hv hs K δ w hK hδ hw
  obtain ⟨L,hwide,hL⟩ := ((wide_section (hp g S hv hs) hK hρ hδ).and
    (eventually_ge_atTop ⌈M⌉₊)).exists
  have hl : M ≤ L := (Nat.le_ceil M).trans (Nat.cast_le.mpr hL)
  have hmp := zero_lt_one.trans_le hM
  have hLp : 0 < L := by exact_mod_cast hmp.trans_le hl
  have ht : Tendsto (fun r : ℝ => 12*r/k) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 12)).atTop_div_const hkr
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hsafe.and ((ht.eventually hwide).and
    ((ht.eventually hclose).and ((ht.eventually_ge_atTop S.t₀).and
      ((ht.atTop_div_const hmp).eventually_ge_atTop S.t₀)))))
  refine ⟨tolerance k L,max 1 R,tolerance_pos hkp hLp,le_max_left _ _,?_⟩
  intro r hr d z hz
  have hpos := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  obtain ⟨hb,h₁,h₂,h₃,h₄⟩ := hR r ((le_max_right _ _).trans hr)
  let Q := AnchorTestCount.box d S D r z
  let l := step Q k
  have hsc := piece_scale (M := L) hs hk hpos h₃
  have hlt : 0 < l := hs.t₀_pos.trans_le h₃
  have hwidth : (Q.D-1)*Q.W ≤ K*S.W l := by
    refine le_trans (b := (D-1)*k*S.W l) ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hs.W_pos hlt).le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsc.2.1 (by change 0 ≤ D-1; linarith)
  have hd : ρ*S.W l ≤ w*Q.W := mul_le_mul hw' hsc.2.2 (hs.W_pos hlt).le hw.le
  have hcost : M*S.B l ≤ K*S.B l :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hs.pos _ hlt).le
  have hread := fun n (hn : good n) =>
    Observe.event_iff (Q := Q) (σ := tolerance k L) (w := w) hpos hz hn
  refine ⟨_,Observe.event_meas Q (tolerance k L) w,hread,?_⟩
  intro Ω _ P _ N hN f hf hoff
  refine redraw_bound hτ hN (hA.1 Ω P N hN) (Observe.event_meas _ _ _)
    (full_bound hpos hz hk hτ hN (Exit.bad_meas Q k (g 0) (S.B (l/M)) (M*S.B l))
      (hb d z hz Ω P N hN) (fun _ _ _ => Exit.bad_local hpos hz hk) ?_) hf hoff
  rintro ⟨J,i⟩ m _
  have ht' := (substrip (Q := Q) hpos hz hk i).2.2.2.1
  obtain ⟨E,_,he,he'⟩ := h₁ _ ht' Q hwidth J m Ω P N hN
  obtain ⟨F,_,hf,hf'⟩ := h₂ _ ht' z.2 Ω P N hN
  refine ⟨E ∪ F,(measure_union_le _ _).trans ((add_le_add he hf).trans_eq ?_),?_⟩
  · rw [← ENNReal.ofReal_add hδ.le hδ.le]
    unfold δ
    rw [add_halves]
  intro y hy n hsp hu
  exact Exit.clear_piece (Q := Q) hpos hz hk hsp hu hsc.1 (Exit.slack_bound hs hM hl h₄)
    hwidth hcost hd (he' y (fun h => hy (.inl h)) n hsp)
    (hf' y (fun h => hy (.inr h)) hsp.2.2.1)

end TetrominoDeposition.Sh.AnchorCylinder

namespace TetrominoDeposition.Sh
universe u

/-- The common exterior-weight estimate for both ordered lists. -/
theorem anchorInterior_of (hA : AnchorCount.{u}) (hc : AnchorSlabCosts.{u})
    (hp : AnchorPairLayers.{u}) (hx : AnchorClose.{u}) : AnchorInterior.{u} :=
  fun _ _ hv hs => AnchorCylinder.inside hA hc hp hx hv hs

end TetrominoDeposition.Sh
