/-
Le Chen. Proof of L:mix-many, fifth part: the cut time. A witness may
jump at the time of the cut itself, and then the pair of witnesses is not next to the cut
there. Just before the cut no path of a finite family jumps, so the pair is next to the cut
and the failures stay.
-/
module

public import TetrominoDeposition.Mix.Many.Beside
public import TetrominoDeposition.Exchange.OptionsChainTarget
import TetrominoDeposition.Exchange.OptionsVisible
import TetrominoDeposition.Shells.CuttingPlanarity.Single
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set Filter Topology

namespace TetrominoDeposition.Mix.Many

open Cell (AxisZ)
open Exchange
open Shells
open Shells.Count

variable {N : ℝ} {Y : AxisZ} {f : Rewards} {p : History}

/-- Every step of a path without option ends at a layer after its time, at a launch. -/
lemma step_after (hp : p.Valid Y none) {d : Decision} (hd : d ∈ p.steps) :
    d.post = after (time d.post) ∧ ∃ k, Launch Y (time d.post) k := by
  obtain ⟨-,-,a,-,h⟩ := hp.2.2.2.2.1 d hd
  rcases h with ⟨t,e,h1,-,h2,-⟩ | ⟨s,h,-⟩ | ⟨s,h,-⟩
  · rw [h2]
    exact ⟨rfl,_,h1⟩
  · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- Just before the time t - a the path does not move. -/
lemma site_early (hp : p.Valid Y none) (t a : ℝ) : ∀ᶠ t' in 𝓝[<] t, ∀ c, t'-a ≤ time c →
    time c < t-a → p.site c = p.site (before (t-a)) := by
  have h : ∀ᶠ t' in 𝓝[<] t, ∀ d ∈ {d | d ∈ p.steps}, time d.post < t-a → time d.post < t'-a := by
    refine (eventually_all_finite (List.finite_toSet p.steps)).mpr fun d _ => ?_
    by_cases hd : time d.post < t-a
    · filter_upwards [Ioo_mem_nhdsLT (show time d.post + a < t by linarith)] with t' ht' _
      linarith [ht'.1]
    · exact .of_forall fun _ k => absurd k hd
  filter_upwards [h] with t' h c h1 h2
  refine CuttingPlanarity.site_quiet hp.2.2.2.1 (Prod.Lex.le_iff.mpr (.inl h2)) fun d hd hcd => ?_
  have h3 : time c ≤ time d.post := Interior.time_mono hcd.le
  have h4 : t-a ≤ time d.post := by
    by_contra! k
    linarith [h d hd k]
  rw [(step_after hp hd).1]
  exact (Diameter.splice_before_lt_after _).trans_le (Selected.after_mono h4)

/-- Two witnesses of the slab, seen from a time just before the cut. -/
theorem pair_early {l : Ordered.Offers} {t e : ℝ} {z : ℤ} {o : Bool → History} (h0 : 0 < t)
    (hN : t ≤ N) (ho : Witnesses l N e t z Y o) :
    ∀ᶠ t' in 𝓝[<] t, CutPair N t' e z Y (rewards l) o := by
  have hv (j) : (o j).Valid Y none := (Visible.path (ho.near j)).1
  filter_upwards [site_early (hv true) t 0,site_early (hv false) t 0,self_mem_nhdsWithin]
    with t' h1 h2 ht'
  simp only [sub_zero] at h1 h2
  have ht' : t' < t := ht'
  refine ⟨ho.near,fun j c hc hct => ?_,fun c hct hm => ?_⟩
  · cases j
    · rw [h2 c hct.ge (hct.trans_lt ht'),ho.one]
      push_cast
      rw [add_sub_cancel_left,abs_one]
    · rw [h1 c hct.ge (hct.trans_lt ht'),ho.list,sub_self,abs_zero]
      exact zero_le_one
  · have hon := (whole_on (Visible.path (ho.near false))).mp hm.1
    exact ho.apart c hon.1 (window_start hon.2.1) (Prod.Lex.le_iff.mpr (.inl (hct.trans ht')))
      hm.2.2

/-- If nothing is launched at the time of the cut, the pair is next to the cut there. -/
theorem pair_here {l : Ordered.Offers} {t e : ℝ} {z : ℤ} {o : Bool → History}
    (hq : ∀ k, ¬ Launch Y t k) (ho : Witnesses l N e t z Y o) :
    CutPair N t e z Y (rewards l) o := by
  have hv (j) : (o j).Valid Y none := (Visible.path (ho.near j)).1
  refine ⟨ho.near,fun j c hc hct => ?_,fun c hct hm => ?_⟩
  · have hs : (o j).site (before t) = (o j).site c := by
      have hle : before t ≤ c := hct ▸ window_start le_rfl
      refine CuttingPlanarity.site_quiet (hv j).2.2.2.1 hle fun d hd hd' => ?_
      obtain ⟨h1,h2⟩ := step_after (hv j) hd
      have h3 : t < time d.post := lt_of_le_of_ne (Interior.time_mono hd'.le) fun k => by
        rw [← k] at h2
        exact h2.elim hq
      exact Prod.Lex.lt_iff.mpr (.inl (hct.trans_lt h3))
    rw [← hs]
    cases j
    · rw [ho.one]
      push_cast
      rw [add_sub_cancel_left,abs_one]
    · rw [ho.list,sub_self,abs_zero]
      exact zero_le_one
  · have hon := (whole_on (Visible.path (ho.near false))).mp hm.1
    exact ho.apart c hon.1 (window_start hon.2.1) (Prod.Lex.le_iff.mpr (.inl hct)) hm.2.2

lemma stays_near {t r K : ℝ} {z : ℤ} (h : StaysIn (t-8*r) (16*r) z K p) :
    ∀ c, p.On none c → |time c - t| ≤ 8*r → |(p.site c:ℝ)-z| ≤ K := fun c hc ht => by
  obtain ⟨h1,h2⟩ := abs_le.mp ht
  exact h c hc ⟨by linarith,by linarith⟩

/-- A failure at the cut, seen from the cut. -/
theorem fails_here {l : Ordered.Offers} {r w b D₀ ξ s t : ℝ} {z : ℤ} (hr : 0 < r)
    (h : FailsAt l N r w b D₀ ξ s t z Y) : FailsNear N r w b D₀ ξ s t z (rewards l) Y := by
  obtain ⟨i,p,q,e,he,cp,cq,sp,sq,h⟩ := h
  refine ⟨i,p,q,e,he,cp,cq,stays_near sp,stays_near sq,h.imp ?_ ?_⟩
  · rintro ⟨x,h1,h2,h3⟩
    exact ⟨x,by linarith,by linarith,h3⟩
  · rintro ⟨c,h1,h2,h3,h4⟩
    exact ⟨c,h1,h2,by rw [h3,sub_self,abs_zero]; exact hr.le,h4⟩

/-- A failure at the cut, seen from a time just before it. -/
theorem fails_early {l : Ordered.Offers} {r w b D₀ ξ s t : ℝ} {z : ℤ} (hr : 0 < r)
    (h0 : 8*r ≤ t) (hN : t+8*r ≤ N) (h : FailsAt l N r w b D₀ ξ s t z Y) :
    ∀ᶠ t' in 𝓝[<] t, FailsNear N r w b D₀ ξ s t' z (rewards l) Y := by
  obtain ⟨i,p,q,e,he,cp,cq,sp,sq,h⟩ := h
  have stay {p : History} (cp : Contender (whole N Y) (price (rewards l) i) e p)
      (sp : StaysIn (t-8*r) (16*r) z (D₀*w) p) {t' : ℝ} (ht' : t' < t)
      (hs : ∀ c, t'-8*r ≤ time c → time c < t-8*r → p.site c = p.site (before (t-8*r))) :
      ∀ c, p.On none c → |time c - t'| ≤ 8*r → |(p.site c:ℝ)-z| ≤ D₀*w := by
    intro c hc hct
    obtain ⟨h1,h2⟩ := abs_le.mp hct
    rcases le_or_gt (t-8*r) (time c) with h3 | h3
    · exact sp c hc ⟨h3,by linarith⟩
    · rw [hs c (by linarith) h3]
      exact sp _ ((whole_on (Visible.path cp)).mpr ⟨.inl rfl,by
        change t-8*r ∈ Icc 0 N
        constructor <;> linarith⟩) ⟨le_rfl,by change t-8*r ≤ _; linarith⟩
  filter_upwards [site_early (Visible.path cp).1 t (8*r),site_early (Visible.path cq).1 t (8*r),
    Ioo_mem_nhdsLT (show t-r < t by linarith)] with t' h1 h2 ⟨h3,h4⟩
  refine ⟨i,p,q,e,he,cp,cq,stay cp sp h4 h1,stay cq sq h4 h2,h.imp ?_ ?_⟩
  · rintro ⟨x,h5,h6,h7⟩
    exact ⟨x,by linarith,by linarith,h7⟩
  · rintro ⟨c,h5,h6,h7,h8⟩
    exact ⟨c,h5,h6,abs_le.mpr ⟨by linarith,by linarith⟩,h8⟩

/-- **One time for a finite family.** At the cut (t, z) with a = lo or lo < t there is a time t' in
[lo, t], as close to t as wanted, at which the pair is next to the cut and all failures stay. -/
theorem good_time {l : Ordered.Offers} {lo t e m D₀ ξ s : ℝ} {z : ℤ} {o : Bool → History}
    {R : Finset ℕ} {r w b : ℕ → ℝ} (hlo : lo ≤ t) (hq : ∀ k, ¬ Launch Y lo k) (h0 : 0 < t)
    (hN : t ≤ N) (hm : 0 < m) (hr : ∀ j ∈ R, 0 < r j ∧ 8*r j ≤ t ∧ t+8*r j ≤ N)
    (ho : Witnesses l N e t z Y o) (hf : ∀ j ∈ R, FailsAt l N (r j) (w j) (b j) D₀ ξ s t z Y) :
    ∃ t', lo ≤ t' ∧ t' ≤ t ∧ t-t' ≤ m ∧ CutPair N t' e z Y (rewards l) o ∧
      ∀ j ∈ R, FailsNear N (r j) (w j) (b j) D₀ ξ s t' z (rewards l) Y := by
  rcases hlo.eq_or_lt with rfl | hlo
  · exact ⟨lo,le_rfl,le_rfl,by linarith,pair_here hq ho,
      fun j hj => fails_here (hr j hj).1 (hf j hj)⟩
  have h1 : ∀ᶠ t' in 𝓝[<] t, ∀ j ∈ (R : Set ℕ),
      FailsNear N (r j) (w j) (b j) D₀ ξ s t' z (rewards l) Y :=
    (eventually_all_finite R.finite_toSet).mpr fun j hj =>
      fails_early (hr j hj).1 (hr j hj).2.1 (hr j hj).2.2 (hf j hj)
  have h2 : ∀ᶠ t' in 𝓝[<] t, t' ∈ Ioo lo t := Ioo_mem_nhdsLT hlo
  have h3 : ∀ᶠ t' in 𝓝[<] t, t' ∈ Ioo (t-m) t := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨t',k1,k2,⟨h4,h5⟩,h6,h7⟩ := ((pair_early h0 hN ho).and (h1.and (h2.and h3))).exists
  exact ⟨t',h4.le,h5.le,by linarith,k1,k2⟩

end TetrominoDeposition.Mix.Many
