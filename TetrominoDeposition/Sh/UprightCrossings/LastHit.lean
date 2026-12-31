/-
Le Chen. T:sh-order, I13e–g. D2. Last-hit decomposition adapted from Shells.Lines.Step,
for the moving tube. Book, Chapter 20. Adapts Sh.AnchorCrossings.LastHit.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Pay

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)

open Diameter (splice_before_lt_after splice_restrict)
open Lines (Unused panel_of lt_of_after_le after_le_before)
variable {X Y : AxisZ} {N : Points} {p : History} {a s v : ℝ} {n : ℕ}

/-- The lower half. V m bounds the costs in the tube through m panels. The path is cut at
its last added launch before the last panel, which lies in the panel m, or at the start
for m = 0, and at its first and last added launches in the last panel. -/
theorem step_lower {W : Strip} {l : Datum} {δ : ℝ} {x₀ : ℤ} (cut : Cutting Y) (h : More X Y N) (hs : 0 < s) {y : ℕ → ℤ}
    {V M : ℕ → ℝ} {L R : ℝ} (hL : 0 ≤ L) (hV₀ : V 0 ≤ 0) (hM : ∀ m, 0 ≤ M m) (hR : 0 ≤ R)
    (best : ∀ m, 1 ≤ m → m ≤ n → ∀ q : History, q.Across Y none (before a) (before (a+m*s)) → W.tube l δ q → q.start = x₀ → q.finish = y m →
      V m ≤ cost v q)
    (finish : ∀ m < n, ∀ q ∈ N, a+m*s ≤ q.1 → q.1 < a+m*s+s → ∀ i : ℤ,
      |(i:ℝ)-q.2.1| ≤ 1 → ∃ r : History,
      r.Across Y none (after q.1) (before (a+m*s+s)) ∧ W.tube l δ r ∧
        r.start = i ∧ r.finish = y (m+1) ∧ cost v r ≤ L)
    (old : ∀ m ≤ n, ∀ c d, IsLayer none c → IsLayer none d →
      before (a+((m:ℝ)-1)*s) ≤ c → before a ≤ c → d ≤ before (a+n*s+s) → ∀ o : History,
        o.Across X none c d →
        W.tube l δ o → -M m ≤ cost v o)
    (new : ∀ q ∈ N, ∀ q' ∈ N, a+n*s ≤ q.1 → q.1 ≤ q'.1 → q'.1 < a+n*s+s → ∀ o : History,
      o.Across Y none (before q.1) (after q'.1) →
        o.start = q.2.1 → |(o.finish:ℝ)-q'.2.1| ≤ 1 → -R ≤ cost v o)
    (hp : p.Across Y none (before a) (before (a+((n+1:ℕ):ℝ)*s)))
    (ht : W.tube l δ p) (hi : p.start = x₀) :
    ∃ m ≤ n, V m-L-2*M m-R ≤ cost v p := by
  have hf : a+((n+1:ℕ):ℝ)*s = a+n*s+s := by push_cast; ring
  have ha := hp
  rw [hf] at ha
  set b := before a with hb
  set c₀ := before (a+n*s) with hc₀
  set e := before (a+n*s+s) with he
  have hbl : IsLayer none b := .inl rfl
  have hcl : IsLayer none c₀ := .inl rfl
  have hel : IsLayer none e := .inl rfl
  have hbc : b ≤ c₀ := Interior.cyl_before (le_add_of_nonneg_right (by positivity))
  have hce : c₀ ≤ e := Interior.cyl_before (by linarith)
  have hwi {c d : Layer} (h₁ : b ≤ c) (h₂ : c ≤ d) (h₃ : d ≤ e) : p.Within c d :=
    ⟨ha.2.1.trans_le h₁,h₂,h₃.trans_eq ha.2.2.symm⟩
  have hplain {m : ℕ} (hm : m ≤ n) {c d : Layer} (hc : IsLayer none c) (hd : IsLayer none d)
      (h₀ : before (a+((m:ℝ)-1)*s) ≤ c) (h₁ : b ≤ c) (h₂ : c ≤ d) (h₃ : d ≤ e)
      (hu : Unused N p c d) : -M m ≤ cost v (p.restrict c d) := by
    refine old m hm c d hc hd h₀ h₁ h₃ _ (h.old cut ha.1 hc hd (hwi h₁ h₂ h₃) hu) ?_
    exact tube_restrict ha.1 ht (hwi h₁ h₂ h₃)
  have hsplit {c d f : Layer} (hc : IsLayer none c) (hd : IsLayer none d) (hf : IsLayer none f)
      (h₁ : b ≤ c) (h₂ : c ≤ d) (h₃ : d ≤ f) (h₄ : f ≤ e) :=
    splice_cost_split cut ha.1 hc hd hf (hwi h₁ (h₂.trans h₃) h₄) h₂ h₃ v
  have hall : cost v p = cost v (p.restrict b e) := by
    rw [← ha.2.1,← ha.2.2]
    have hr := splice_pay cut ha.1 ha.1.1 ha.1.2.1 ⟨le_rfl,ha.1.2.2.1,le_rfl⟩
    have he := splice_cost_zero cut ha.1 ⟨ha.1.1,le_rfl,ha.1.2.2.1⟩ v
    have hf' := splice_cost_zero cut ha.1 ⟨ha.1.2.1,ha.1.2.2.1,le_rfl⟩ v
    simp only [cost,History.duration,History.restrict] at he hf' hr ⊢
    linarith only [he,hf',hr]
  -- the part through the last added launch before the last panel
  obtain ⟨m,hm,c,hc,h₁,h₂,h₃,hu,hcost⟩ : ∃ m ≤ n, ∃ c, IsLayer none c ∧ b ≤ c ∧ c ≤ c₀ ∧
      before (a+((m:ℝ)-1)*s) ≤ c ∧ Unused N p c c₀ ∧
        V m-L ≤ cost v (p.restrict b c) := by
    rcases h.last_hit p b c₀ with hu | ⟨q,hq,h₁,h₂,h₃,hu⟩
    · refine ⟨0,n.zero_le,b,hbl,le_rfl,hbc,Interior.cyl_before ?_,hu,?_⟩
      · push_cast; linarith
      · rw [splice_cost_zero cut ha.1 ⟨hbl,ha.2.1.le,(hbc.trans hce).trans_eq ha.2.2.symm⟩]
        linarith
    · obtain ⟨m,hm,h₄,h₅⟩ := panel_of hs (Interior.time_mono h₁) (lt_of_after_le h₂)
      have hal : IsLayer none (after q.1) := .inr (.inl rfl)
      have hba : b ≤ after q.1 := h₁.trans (splice_before_lt_after _).le
      have hma : before (a+m*s) ≤ after q.1 :=
        (Interior.cyl_before h₄).trans (splice_before_lt_after _).le
      have hae : after q.1 ≤ before (a+m*s+s) := after_le_before h₅
      obtain ⟨r,hr,hj,hr₁,hr₂,hr₃⟩ := finish m hm q hq h₄ h₅ (p.site (after q.1))
        (by
          have := Count.Exc.step cut ha.1 (ha.2.1.trans_le h₁)
            ((h₂.trans hce).trans_eq ha.2.2.symm)
          rwa [h₃] at this)
      have hw := hwi le_rfl hba (h₂.trans hce)
      obtain ⟨hz,hz₁,hz₂⟩ := splice_restrict cut ha.1 hbl hal hw
      obtain ⟨hj₁,hj₂,hj₃,hj₄⟩ := combine v hz hr (hz₂.trans hr₁.symm)
        (tube_restrict ha.1 ht hw) hj
      refine ⟨m+1,hm,after q.1,hal,hba,h₂,?_,hu,?_⟩
      · refine le_trans (Interior.cyl_before ?_) hma
        push_cast; linarith
      · have hf' : a+((m+1:ℕ):ℝ)*s = a+m*s+s := by push_cast; ring
        rw [← hf'] at hj₁
        have := best (m+1) (Nat.succ_pos m) hm _ hj₁ hj₃
          ((show (p.restrict b (after q.1)).start = x₀ by
            rw [hz₁,← ha.2.1,site_initial ha.1,hi])) (hj₂.trans hr₂)
        linarith only [this,hj₄,hr₃]
  have hbe := hsplit hbl hc hel le_rfl h₁ (h₂.trans hce) le_rfl
  have hMm := hM m
  refine ⟨m,hm,?_⟩
  rcases h.first_hit p c₀ e with hu' | ⟨q,hq,h₄,h₅,h₆,hu'⟩
  · have := hplain hm hc hel h₃ h₁ (h₂.trans hce) le_rfl (fun q hq h₇ h₈ => by
      rcases lt_or_ge q.1 (a+n*s) with hlt | hge
      · exact hu q hq h₇ (after_le_before hlt)
      · exact hu' q hq (Interior.cyl_before hge) h₈)
    linarith
  · rcases h.last_hit p c₀ e with hu'' | ⟨q',hq',h₇,h₈,h₉,hu''⟩
    · exact (hu'' q hq h₄ h₅ h₆).elim
    have hqq : q.1 ≤ q'.1 := by
      by_contra! hlt
      exact hu'' q hq (after_le_before hlt) h₅ h₆
    have hl₁ : IsLayer none (before q.1) := .inl rfl
    have hl₂ : IsLayer none (after q'.1) := .inr (.inl rfl)
    have hc₁ : c ≤ before q.1 := h₂.trans h₄
    have hc₂ : before q.1 ≤ after q'.1 :=
      (Interior.cyl_before hqq).trans (splice_before_lt_after _).le
    have hs₁ := hsplit hc hl₁ hel h₁ hc₁ (hc₂.trans h₈) le_rfl
    have hs₂ := hsplit hl₁ hl₂ hel (h₁.trans hc₁) hc₂ h₈ le_rfl
    have k₁ := hplain hm hc hl₁ h₃ h₁ hc₁ (hc₂.trans h₈) (fun r hr h₁₀ h₁₁ => by
      rcases lt_or_ge r.1 (a+n*s) with hlt | hge
      · exact hu r hr h₁₀ (after_le_before hlt)
      · exact hu' r hr (Interior.cyl_before hge) h₁₁)
    have k₂ := hplain hm hl₂ hel (h₃.trans (hc₁.trans hc₂)) (h₁.trans (hc₁.trans hc₂)) h₈ le_rfl hu''
    obtain ⟨ho,ho₁,ho₂⟩ := splice_restrict cut ha.1 hl₁ hl₂ (hwi (h₁.trans hc₁) hc₂ h₈)
    have k₃ := new q hq q' hq' (Interior.time_mono h₄) hqq (lt_of_after_le h₈) _ ho
      (ho₁.trans h₆) (by
        have := Count.Exc.step cut ha.1 (ha.2.1.trans_le (hbc.trans h₇))
          (h₈.trans_eq ha.2.2.symm)
        rwa [h₉,← ho₂] at this)
    linarith

end TetrominoDeposition.Sh.Upright.Crossing
