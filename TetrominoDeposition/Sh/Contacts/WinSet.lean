/-
Le Chen. T:sh-order. Localize the two exclusions by filling in the exterior.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.ExclusionHull
public import TetrominoDeposition.Sh.Contacts.Affected
public import TetrominoDeposition.Sh.Contacts.FastBand
public import TetrominoDeposition.Sh.Contacts.FastCarry

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

open Shells Filter
open AnchorTest (returns fast twoFast band)
open Cell (Bits ClockField fieldOf clocksOf SitePaths field_sites)
open Cell.Competition (countsOf)
open Cell.SpatialTest (box IsLocal)
open Cell.BoxRedraw (redraw strip local_hull)
open Cell.Slab (near box_strip strip_mono deep_local redraw_sites region_redraw)

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s ℓ : Time} {i : ℤ} {w k : ℕ} {b v : ℝ}

/-- The inner positive event only sees the resampled band. The outer
exception has room for all paths from that band on the closed slab,
including their possible first and last instantaneous departures. -/
lemma win_set (hc : MarkedClocks 1 P N (fun _ => full)) (hℓ : 0 < ℓ)
    (hk : 73 * (ℓ : ℝ) ≤ k) {F : Set ClockField} {e : ℝ≥0∞}
    (loc : IsLocal (box (s+ℓ) ℓ i w) F)
    (hF : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (N' : Ω' → Counts), Clocks P' N' →
      (∀ᵐ x ∂P', fieldOf (N' x) full ∈ F → returns (N' x) s ℓ i w ((v+b) * ℓ)) ∧
      P' {x | twoFast (N' x) v s ℓ i w (0.995 * b * ℓ)} ≤ e ∧
      P' {x | ∃ p, fast (N' x) v s ℓ i w (3 * b * ℓ) p} ≤ e) :
    ∃ V : Set ClockField, IsLocal (box (s+ℓ) ℓ i (w+4*k)) V ∧
      P {x | fieldOf (N x) full ∈ V} ≤
        e + e + ((2*w+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(ℓ : ℝ))) ∧
      ∀ (n : Counts) (M : Bits), good n → (∀ j, ¬ ring n j s) → fieldOf n M ∈ F \ V →
        returns n s ℓ i w ((v+b) * ℓ) ∧
        (¬ twoFast n v s ℓ i w (0.995 * b * ℓ)) ∧
        ¬ ∃ p, fast n v s ℓ i w (3 * b * ℓ) p := by
  have hs : s ≤ s+ℓ := le_self_add
  have hℓ' := NNReal.coe_pos.mpr hℓ
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (fun he => by
    rw [he,Nat.cast_zero] at hk
    linarith)
  rw [box_strip] at loc ⊢
  let S := near i (w+4*k)
  have hloc : IsLocal (strip S s (s+ℓ)) F := by
    apply loc.mono
    apply strip_mono
    exact fun x hx => le_trans (show |(x : ℝ) - i| ≤ w from hx)
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨T₁,m₁,p₁,f₁⟩ := return_hull hc loc.measurableSet
    (s := s) (ℓ := ℓ) (i := i) (w := w) (v := v) (b := b)
    (fun _ _ _ _ _ h => (hF _ _ _ h).1)
  obtain ⟨T₂,m₂,p₂,f₂⟩ := fast_hull hc (s := s) (ℓ := ℓ) (i := i)
    (w := w) (v := v) (b := b) (e := e) (fun _ _ _ _ _ h => (hF _ _ _ h).2)
  obtain ⟨D,ld,pd,fd⟩ := local_hull hc S hs (m₁.union m₂)
  obtain ⟨E,le',fe,pe⟩ := deep_local.{u} hs i w k hℓ' (by simp) hk
  refine ⟨D ∪ E,ld.union le',?_,?_⟩
  · have hd : P {x | fieldOf (N x) full ∈ D} ≤ e+e := pd.trans
      ((measure_union_le _ _).trans ((add_le_add p₁ p₂).trans (by rw [zero_add])))
    exact (measure_union_le _ _).trans (add_le_add hd (pe _ Ω P _ _ hc))
  intro n M hn hquiet hwin
  obtain ⟨hf,hno⟩ := hwin
  have hd : fieldOf n M ∉ D := fun h => hno (.inl h)
  have hdeep := fe n M hn.1 fun h => hno (.inr h)
  obtain ⟨x,hx,hr,hq⟩ := ((not_eventually.mp (mt (fd (fieldOf n M)) hd)).and_eventually
    ((regular_ae hc.1).and (ae_all_iff.mpr fun j => Cell.quiet_at hc.1 j s))).exists
  let X := fieldOf (N x) full
  let Y := redraw S s (s+ℓ) X (fieldOf n M)
  have mx : SitePaths X := field_sites hr full
  have mn := field_sites hn.1 M
  have my : SitePaths Y := redraw_sites hs mx mn
  have hy : Y ∈ F := (hloc.agree (region_redraw hs mx mn)).mpr hf
  have hyq := redraw_quiet mx mn
    (show ∀ j, ¬ ring (countsOf X) j s by rw [show countsOf X = N x from Cell.Competition.countsOf_field hr full]; exact hq) S hs
  have hret := f₁ Y my hy (fun g => hx (.inl g))
  obtain ⟨hm,h₂,h₁⟩ := f₂ Y my (fun g => hx (.inr g))
  have eq := redraw_rings mx hn.1 M S hs
  have conf (g : ℝ) (p : History) (hp : fast n v s ℓ i w g p) :
      ∀ c ∈ Icc p.first p.last, p.site c ∈ band i (w+4*k) := by
    obtain ⟨a,b',hi,hp,hw,_⟩ := hp
    have hy' : |p.start - i| ≤ (w : ℤ) := by
      exact_mod_cast (show |(p.start : ℝ) - i| ≤ w from hw)
    rw [hp.2.1,hp.2.2]
    exact path_band hn hquiet hk1 hi hp hw (hdeep _ hy')
  refine ⟨?_,fun h => h₂ (twoFast_carry hn.1 hm hquiet hyq eq (conf _) h),?_⟩
  · obtain ⟨p,hp,hb,he,hconf,hpay⟩ := hret
    refine ⟨p,?_,hb,he,hconf,hpay⟩
    refine Anchor.transfer hm hn.1 (Anchor.span_pre hs) hp ?_
    intro z h₁' h₂'
    have hz₁ := post_le_pre h₂'
    have hz₂ : -((s+ℓ : Time) : ℝ) ≤ -(z : ℝ) := Prod.Lex.monotone_fst _ _ h₁'
    have hband := hconf _ (Anchor.on_path hp (.inl rfl) ⟨h₁',(Anchor.pre_le_post _).trans h₂'⟩)
    exact (eq _ (le_trans (show |(p.site (Anchor.pre z) : ℝ) - i| ≤ w from hband)
      (le_add_of_nonneg_right (by positivity))) z
      ⟨hz₁,NNReal.coe_le_coe.mp (neg_le_neg_iff.mp hz₂)⟩).symm
  · rintro ⟨p,hp⟩
    exact h₁ ⟨p,fast_carry hn.1 hm hquiet hyq eq (conf _) hp⟩

end TetrominoDeposition.Sh.Contacts
