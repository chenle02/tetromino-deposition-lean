/-
Le Chen. P:tt-many, many meetings, from one application of the argument for each
separation (`ClosingSupply`). Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsClosure
public import TetrominoDeposition.Exchange.OptionsFailure
public import TetrominoDeposition.Exchange.OptionsOldPaths
public import TetrominoDeposition.Exchange.OptionsManyTarget
public import TetrominoDeposition.Exchange.OptionsClosing

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

open Shells PriceSample
open Shells.Count (Reached whole price)
open Shells.Variables (Scales indices radius)
open Graphical (Counts Time good)
open Cell.Chord (Film frames flags tape)

namespace Many

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits}

/-- On a slab with good clocks both maxima are attained. -/
lemma reached_slab {n : Counts} {b : Cell.Bits} {hor : Time} {Y : Cell.AxisZ} (hn : good n)
    (h : Shifted n b hor Y) (l : Ordered.Offers) : Reached (hor:ℝ) Y (rewards l) := by
  have key : ∀ l' : Ordered.Offers, ∃ p, Whole n b hor p ∧
      ∃ k, l'.site k = p.start ∧ mAVal n b hor l' - (l'.offer k + p.reward) ≤ 0 := by
    intro l'
    obtain ⟨k,p,hp,hk,he⟩ := mABot_attained hn
      (TetrominoDeposition.Exchange.PriceTable.mABot_ne_bot_of_good hn l')
    refine ⟨p,hp,k,hk,le_of_eq ?_⟩
    rw [mAVal,he]
    exact sub_self _
  choose p hp hs using key
  exact (contenders_count (β := 0) (p := fun j => p (if j then l else single l)) hn h
    (fun _ => hp _) (fun _ => hs _)).1

/-- Films: almost every axis has both maxima on [0,H]. -/
lemma reached_film {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hρ : MarkedClocks α ρ frames flags) {H : ℝ} (hH : 0 ≤ H) (l : Ordered.Offers) :
    ∀ᵐ z ∂ρ.prod ρ, Reached H (axis z) (rewards l) := by
  obtain ⟨Φ,hΦ,he⟩ := film_shift hρ H 0
  have hg : ∀ᵐ f ∂ρ, good (frames f) := (Cell.search_event hρ.1).mono fun _ h => h.1
  filter_upwards [he,hΦ.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae hg)] with w hw hn
  have h : Shifted (frames (Φ w).2) (flags (Φ w).2) H.toNNReal (axis w) := by
    intro t ht i e
    have k := hw.2 t i e
    rw [add_zero] at k
    rw [Real.coe_toNNReal _ hH]
    refine k.symm.trans ?_
    simp only [Launch,ite_eq_right ht.not_gt]
    rfl
  have := reached_slab hn h l
  rwa [Real.coe_toNNReal _ hH] at this

/-- The clocks of the family. -/
lemma reached_clocks (hN : MarkedClocks α P N B) {H : ℝ} (hH : 0 ≤ H) (l : Ordered.Offers) :
    ∀ᵐ z ∂P.prod P,
      Reached H (Prod.map (Cell.stored N B) (Cell.stored N B) z) (rewards l) := by
  obtain ⟨ρ,hρp,hρ,-⟩ := Cell.Chord.build_model hN
  obtain ⟨f,hf,he⟩ := Cell.Chord.onto_model hN hρ
  have hread : ∀ᵐ ω ∂P, Cell.stored N B ω = half (f ω) := by
    filter_upwards [he] with ω hω
    have h1 : frames (f ω) = N ω := congrArg Prod.fst hω
    have h2 : flags (f ω) = B ω :=
      congrArg (fun r : Cell.Catalogue => fun p => (r.2 p).2) hω
    change _ = Cell.stored frames flags (f ω)
    simp only [Cell.stored,Function.comp,Cell.clocksOf,h1,h2]
  filter_upwards [(hf.prod hf).quasiMeasurePreserving.ae (reached_film hρ hH l),
    Measure.quasiMeasurePreserving_fst.ae hread,
    Measure.quasiMeasurePreserving_snd.ae hread] with z h1 h2 h3
  change Reached H (Cell.stored N B z.1,Cell.stored N B z.2) _
  rw [h2,h3]
  exact h1

/-- At one radius: the meetings are read in one system with the clocks of the slab, and the
separation in another. -/
lemma fails_one {s : System} (hs : s.Admissible) {Y₁ Y₂ : Cell.AxisZ} {r W b D₀ ξ₁ ξ₂ w₀ : ℝ}
    (h₁ : Shifted s.counts s.bits s.hor.toNNReal Y₁)
    (h₂ : Shifted s.counts s.bits s.hor.toNNReal Y₂) (hr : 0 < r) (hb : 0 ≤ b)
    (hc : 8*r < s.cut.1) (hc' : 8*r < s.rest)
    (h : ¬ s.MeetsMany r W b D₀ ξ₁ (min ξ₁ ξ₂) w₀) :
    FailsAt s.list s.hor r W b D₀ ξ₁ 1 s.cut.1 s.cut.2 Y₁ ∨
      FailsAt s.list s.hor r W b D₀ ξ₂ w₀ s.cut.1 s.cut.2 Y₂ := by
  have both : ∀ {ξ w : ℝ} {Y : Cell.AxisZ}, Shifted s.counts s.bits s.hor.toNNReal Y →
      ¬ s.MeetsMany r W b D₀ ξ ξ w → FailsAt s.list s.hor r W b D₀ ξ w s.cut.1 s.cut.2 Y := by
    intro ξ w Y hY hf
    obtain ⟨J,p,q,e,c₁,c₂,t₁,t₂,hh⟩ := failureSupply s Y r W b D₀ ξ ξ w hs hY hr hc hc' hf
    refine ⟨J,p,q,e,?_,c₁,c₂,t₁,t₂,hh.imp And.right And.right⟩
    rcases hh with ⟨he,-⟩ | ⟨he,-⟩ <;> exact he.le
  by_cases hm : s.MeetsMany r W b D₀ ξ₁ ξ₁ 1
  · refine .inr ((both (ξ := min ξ₁ ξ₂) h₂ fun k => h fun J p q =>
      ⟨(hm J p q).1,(k J p q).2⟩).imp fun i ⟨p,q,e,he,k⟩ => ⟨p,q,e,he.trans ?_,k⟩)
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hb
  · exact .inl (both h₁ hm)

/-- The bulk of cuts keeps the room 60 n^e + 1 at both ends. -/
lemma bulk_room {ρ ζ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1/2) : ∀ᶠ n : ℕ in atTop,
    ∀ o ∈ bulk n ((n:ℝ)^(1+ζ)) ρ, 60*(n:ℝ)^(1-ρ/4)+1 ≤ o.1 ∧
      o.1+60*(n:ℝ)^(1-ρ/4)+1 ≤ (n:ℝ)^(1+ζ) := by
  filter_upwards [(nat_power (show 0 < ρ/8 by positivity)).eventually_ge_atTop 61,
    eventually_ge_atTop 1] with n h1 hn o ho
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have e1 : (n:ℝ)^(1-ρ/8) = (n:ℝ)^(ρ/8) * (n:ℝ)^(1-ρ/4) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have p0 : 0 < (n:ℝ)^(1-ρ/4) := Real.rpow_pos_of_pos hn0 _
  have hp : 1 ≤ (n:ℝ)^(1-ρ/4) := Real.one_le_rpow hn1 (by linarith)
  have k : 60*(n:ℝ)^(1-ρ/4)+1 ≤ o.1 := by
    refine le_trans ?_ ho.1
    rw [e1]
    have := mul_le_mul_of_nonneg_right h1 p0.le
    linarith
  exact ⟨k,by linarith [ho.2.1]⟩

end Many

open Many in
/-- The statement from one application of the argument for each separation. -/
theorem many_of_closing.{u} (hC : ClosingSupply.{u}) : ManySupply.{u} := by
  classical
  intro α _ Ω _ P _ N B hN h f Q v S hS hV hI hCnt b ρ ζ g η good hb hρ hρ1 hζ hζρ hη hηa hηb hg
    hgρ hgζ hG F hpath D₀ ε hD₀ hε hε1
  have hg2 : g ≤ 1/2 := by nlinarith [hS.ab.trans hS.b_lt]
  have hde : 1-ρ/2 < 1-ρ/4 := by linarith
  have hd0 : 0 < 1-ρ/2 := by linarith
  have run := fun w hw => hC α Ω P N B hN S v hS hV hI hCnt (1-ρ/2) (1-ρ/4) D₀ (ε/2) w hd0 hde
    hD₀ (half_pos hε) hw
  obtain ⟨ξ,hξ,-,κ₁,K₁,hκ₁,hK₁,h₁⟩ := run 1 one_pos
  refine ⟨ξ,hξ,fun w₀ hw₀ => ?_⟩
  obtain ⟨ξ₂,hξ₂,-,κ₂,K₂,hκ₂,hK₂,h₂⟩ := run w₀ hw₀
  obtain ⟨K₃,hK₃,h₃⟩ := hpath 1 one_pos
  let c := min (min κ₁ κ₂) 1
  have hc0 : 0 < c := lt_min (lt_min hκ₁ hκ₂) one_pos
  refine ⟨min ξ ξ₂,lt_min hξ hξ₂,min_le_left _ _,c,K₁+K₂+K₃,hc0,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,sites_room hS hg2,bulk_room (ζ := ζ) hρ hρ1,
    cost_big hS b 5 hd0,eventually_ge_atTop 1] with n h₁ h₂ h₃ hsites hroom hcost hn l hl
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hFN : F.N n = (n:ℝ)^(1+ζ) := rfl
  have hH : 0 ≤ F.N n := Real.rpow_nonneg hn0.le _
  have hH2 : F.N n ≤ (n:ℝ)^(2:ℝ) := by
    rw [hFN]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  let s := 5 * Real.log (2+n) ^ b + 5
  have hs0 : 0 ≤ s := by
    have : 0 ≤ Real.log (2+n)^b := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    positivity
  have hs1 : s ≤ S.B ((n:ℝ)^(1-ρ/2)) := hcost _ le_rfl
  obtain ⟨w₁,w₂⟩ := allowed_window hl hsites
  have w₁' : ∀ k, |(l.site k:ℝ)| ≤ (n:ℝ)^(2:ℝ) := fun k => by
    have := w₁ k
    change |(l.site k:ℝ)-0| ≤ _ at this
    rwa [sub_zero] at this
  have w₂' : |(l.j:ℝ)| ≤ (n:ℝ)^(2:ℝ) := by
    change |(l.j:ℝ)-0| ≤ _ at w₂
    rwa [sub_zero] at w₂
  have hr := reached_clocks hN hH l
  have hr' := fun (σ : Measure Film) [IsProbabilityMeasure σ]
    (hσ : MarkedClocks α σ frames flags) => reached_film hσ hH l
  obtain ⟨E₁,mE₁,pE₁,g₁⟩ := h₁ (F.N n) s l hH hH2 hs0 hs1 w₁' w₂' hr hr'
  obtain ⟨E₂,mE₂,pE₂,g₂⟩ := h₂ (F.N n) s l hH hH2 hs0 hs1 w₁' w₂' hr hr'
  let bad := {ω | ¬ ∀ᵐ o ∂F.ν n, 0 < (F.sample n l).weight o ω →
    PathsAt (N ω) (B ω) (F.N n) l o s}
  let E := E₁ ∪ E₂ ∪ toMeasurable P bad
  have mE : MeasurableSet E := (mE₁.union mE₂).union (measurableSet_toMeasurable _ _)
  have power : ∀ {κ K : ℝ}, c ≤ κ → 0 < K → ENNReal.ofReal (K*(n:ℝ)^(-κ)) ≤
      ENNReal.ofReal (K*(n:ℝ)^(-c)) := fun hκ hK => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hK.le)
  have hx : (0:ℝ) ≤ (n:ℝ)^(-c) := by positivity
  refine ⟨E,lost F N B n l s,mE,?_,lost_meas hN hG n l s,
    lost_null hN hG mE (fun ω hω => ?_) _,?_⟩
  · refine union_power (by positivity) hK₃.le hx (union_power hK₁.le hK₂.le hx
      (pE₁.trans (power ((min_le_left _ _).trans (min_le_left _ _)) hK₁))
      (pE₂.trans (power ((min_le_left _ _).trans (min_le_right _ _)) hK₂))) ?_
    rw [measure_toMeasurable]
    exact (h₃ l hl).trans (power (min_le_right _ _) hK₃)
  · exact not_not.mp fun k => hω (.inr (subset_toMeasurable P bad k))
  intro ω hω o ho hz hwt X sys hX D
  obtain ⟨r₁,r₂⟩ := hroom o ho
  have p0 : 0 < (n:ℝ)^(1-ρ/4) := Real.rpow_pos_of_pos hn0 _
  have ho0 : 0 ≤ o.1 := by linarith
  have ho1 : o.1 ≤ F.N n := by rw [hFN]; linarith
  have hP := paths_off hG hz ho0 ho1 hwt
  obtain ⟨Y₁,s₁,-,c₁⟩ := g₁ ω (fun k => hω (.inl (.inl k))) o.1 o.2 r₁ r₂ ho.2.2
  obtain ⟨Y₂,s₂,-,c₂⟩ := g₂ ω (fun k => hω (.inl (.inr k))) o.1 o.2 r₁ r₂ ho.2.2
  obtain ⟨p₁,-,a₁,a₂,a₃,a₄⟩ := PathsAt.slab hX.good s₁ hH ho1 hP
  obtain ⟨p₂,-,b₁,b₂,b₃,b₄⟩ := PathsAt.slab hX.good s₂ hH ho1 hP
  have k₁ := c₁ p₁ ⟨a₁,a₂,a₃,a₄⟩
  have k₂ := c₂ p₂ ⟨b₁,b₂,b₃,b₄⟩
  refine le_trans ?_ ((add_le_add k₁ k₂).trans (by rw [← add_mul,add_halves]))
  norm_cast
  refine le_trans (Finset.card_le_card fun j hj => ?_) (Finset.card_union_le _ _)
  obtain ⟨hj,hf⟩ := Finset.mem_filter.mp hj
  obtain ⟨-,hj₂⟩ := radius_range (by linarith : 0 ≤ 1-ρ/4) hn1 hj
  have hr0 : 0 < radius j := by unfold Shells.Variables.radius; positivity
  rw [Finset.mem_union,Finset.mem_filter,Finset.mem_filter]
  refine (fails_one (s := sys) hX s₁ s₂ hr0 (hS.pos _ hr0).le ?_ ?_ hf).imp (⟨hj,·⟩) (⟨hj,·⟩)
  · change _ < o.1
    linarith
  · change _ < F.N n - o.1
    rw [hFN]
    linarith

/-- P:tt-many, as. -/
theorem manySupply.{u} : ManySupply.{u} := many_of_closing closingSupply

end TetrominoDeposition.Exchange
