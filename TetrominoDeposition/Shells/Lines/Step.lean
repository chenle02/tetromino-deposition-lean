/-
Le Chen. One panel of the prescription. The upper half joins a return to two old
connections. The lower half cuts a path of the changed clocks at its last added launch before
the panel and at its first and last added launches in the panel. Book, Chapter 16,
E:tt-correct.
-/
module

public import TetrominoDeposition.Shells.Lines.Batch
public import TetrominoDeposition.Shells.Lines.Returns
public import TetrominoDeposition.Shells.Count.ExcStep

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (splice_before_lt_after splice_restrict splice_cost_split splice_cost_zero)
open GainLinks (Links links_join)

variable {X Y : AxisZ} {N : Set (ℝ × Tag)} {p : History} {a s v : ℝ} {J : ℕ → Set ℤ}
  {x₀ : ℤ} {n : ℕ}

/-- The upper half: a connection, a return and a connection in the next panel. -/
theorem reach_step (cut : Cutting Y) {y y' i k k' : ℤ} {h h' h'' r r' g w : ℝ}
    (hs : h+h'+h'' = s) (hr : Reach a s v J x₀ n y k Y)
    (h₁ : Links (a+n*s) h v r {y} {i} (J n) Y)
    (h₂ : Return v (a+n*s+h) h' w g i Y) (hw : siteWindow i w ⊆ J n)
    (h₃ : Links (a+n*s+h+h') h'' v r' {i} {y'} (J n) Y)
    (hk : r-g+r' ≤ v*s-(k'-k:ℤ)) : Reach a s v J x₀ (n+1) y' k' Y := by
  have hm : Links (a+n*s+h) h' v (-g) {i} {i} (J n) Y := by
    rintro _ rfl _ rfl
    obtain ⟨p,hp,hi,hf,hc,hg⟩ := h₂
    exact ⟨p,⟨hp,fun c hc' => hw (hc c hc')⟩,hi,hf,hg⟩
  have h₄ := links_join cut (links_join cut h₁ hm) (by rw [← add_assoc]; exact h₃)
  rw [hs] at h₄
  refine ⟨y,k,hr,fun u hu z hz => ?_⟩
  obtain ⟨p,hp,hi,hf,hc⟩ := h₄ u hu z hz
  exact ⟨p,hp,hi,hf,hc.trans (by linarith)⟩

/-- The panel of a time in the strip. -/
theorem panel_of (hs : 0 < s) {t : ℝ} (h₀ : a ≤ t) (h₁ : t < a+n*s) :
    ∃ m < n, a+m*s ≤ t ∧ t < a+m*s+s := by
  have hq : 0 ≤ (t-a)/s := div_nonneg (sub_nonneg.mpr h₀) hs.le
  have hl := Nat.floor_le hq
  have hu := Nat.lt_floor_add_one ((t-a)/s)
  rw [le_div_iff₀ hs] at hl
  rw [div_lt_iff₀ hs] at hu
  refine ⟨⌊(t-a)/s⌋₊,?_,by linarith,by linarith⟩
  have : (⌊(t-a)/s⌋₊:ℝ)*s < n*s := by linarith
  exact_mod_cast lt_of_mul_lt_mul_right this hs.le

/-- A path in the tube, left at the layer c in the panel m for a path that ends with
this panel. -/
theorem tubed_leave (cut : Cutting Y) (hs : 0 ≤ s) (hp : Tubed a s J n Y p) {m : ℕ} (hm : m < n)
    {c : Layer} (hc : IsLayer none c) (h₁ : before (a+m*s) ≤ c) (h₂ : c ≤ before (a+m*s+s))
    {q : History} (hq : q.Across Y none c (before (a+m*s+s))) (hj : q.Confined none (J m))
    (he : p.site c = q.start) :
    ∃ r, Tubed a s J (m+1) Y r ∧ r.start = p.start ∧ r.finish = q.finish ∧
      r.cost v = (p.restrict (before a) c).cost v+q.cost v := by
  have hf : a+((m+1:ℕ):ℝ)*s = a+m*s+s := by push_cast; ring
  have h₀ : before a ≤ before (a+m*s) :=
    Interior.cyl_before (le_add_of_nonneg_right (mul_nonneg m.cast_nonneg hs))
  have h₃ : before (a+m*s+s) ≤ before (a+n*s) := by
    refine Interior.cyl_before ?_
    have : (m:ℝ)+1 ≤ n := by exact_mod_cast hm
    nlinarith
  have hw : p.Within (before a) c :=
    ⟨hp.1.2.1.le,h₀.trans h₁,(h₂.trans h₃).trans_eq hp.1.2.2.symm⟩
  obtain ⟨hu,hu₁,hu₂⟩ := splice_restrict cut hp.1.1 (.inl rfl) hc hw
  have su := (cut.1 p none hp.1.1 _ _ (.inl rfl) hc hw).2
  have hfs := hu₂.trans he
  obtain ⟨h₄,h₅⟩ := Diameter.splice_two cut hu hq hfs
  obtain ⟨sl,sr⟩ := Selected.joined_sites cut hu hq hfs
  refine ⟨_,⟨by rw [hf]; exact h₄,fun k hk d hd hd₁ hd₂ => ?_⟩,?_,h₅,?_⟩
  · have hda : before a ≤ d := h₄.2.1.symm.trans_le hd.2.1
    rcases le_total d c with hdc | hdc
    · rw [sl d ⟨hda,hdc⟩,su d ⟨hda,hdc⟩]
      exact hp.2 k (hk.trans_le hm) d ⟨hd.1,hp.1.2.1.trans_le hda,
        ((hdc.trans h₂).trans h₃).trans_eq hp.1.2.2.symm⟩ hd₁ hd₂
    · have hde : d ≤ before (a+m*s+s) := hd.2.2.trans_eq h₄.2.2
      rw [sr d ⟨hdc,hde⟩]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · have hb : before (a+k*s+s) ≤ before (a+m*s) := by
          refine Interior.cyl_before ?_
          have : (k:ℝ)+1 ≤ m := by exact_mod_cast hk
          nlinarith
        have hdc' : d = c := le_antisymm (hd₂.trans (hb.trans h₁)) hdc
        subst hdc'
        have hqs : q.site d = q.start := by
          rw [Diameter.splice_start cut hq.1,hq.2.1]
        rw [hqs,← he]
        exact hp.2 k (hk.trans hm) d ⟨hd.1,hp.1.2.1.trans_le hda,
          (h₂.trans h₃).trans_eq hp.1.2.2.symm⟩ hd₁ hd₂
      · exact hj d ⟨hd.1,hq.2.1.trans_le hdc,hde.trans_eq hq.2.2.symm⟩
  · change (p.restrict (before a) c).start = _
    rw [hu₁,← hp.1.2.1,Diameter.splice_start cut hp.1.1]
  · rw [History.cost,History.cost,History.cost,Diameter.splice_join_reward,Int.cast_add]
    have : (p.restrict (before a) c).last = q.first := hu.2.2.trans hq.2.1.symm
    simp only [History.duration,History.join] at this ⊢
    rw [this]
    ring

/-- The lower half. V m bounds the costs in the tube through m panels. The path is cut at
its last added launch before the last panel, which lies in the panel m, or at the start
for m = 0, and at its first and last added launches in the last panel. -/
theorem step_lower (cut : Cutting Y) (h : More X Y N) (hs : 0 < s) {y : ℕ → ℤ}
    {V M : ℕ → ℝ} {L R : ℝ} (hL : 0 ≤ L) (hV₀ : V 0 ≤ 0) (hM : ∀ m, 0 ≤ M m) (hR : 0 ≤ R)
    (best : ∀ m, 1 ≤ m → m ≤ n → ∀ q, Tubed a s J m Y q → q.start = x₀ → q.finish = y m →
      V m ≤ q.cost v)
    (finish : ∀ m < n, ∀ q ∈ N, a+m*s ≤ q.1 → q.1 < a+m*s+s → ∀ i ∈ J m,
      |(i:ℝ)-q.2.1| ≤ 1 → ∃ r : History,
      r.Across Y none (after q.1) (before (a+m*s+s)) ∧ r.Confined none (J m) ∧
        r.start = i ∧ r.finish = y (m+1) ∧ r.cost v ≤ L)
    (old : ∀ m ≤ n, ∀ c d, IsLayer none c → IsLayer none d →
      before (a+((m:ℝ)-1)*s) ≤ c → before a ≤ c → d ≤ before (a+n*s+s) → ∀ o : History,
        o.Across X none c d →
        (∀ k ≤ n, before (a+k*s) ≤ c → c ≤ before (a+k*s+s) → o.start ∈ J k) → -M m ≤ o.cost v)
    (new : ∀ q ∈ N, ∀ q' ∈ N, a+n*s ≤ q.1 → q.1 ≤ q'.1 → q'.1 < a+n*s+s → ∀ o : History,
      o.Across Y none (before q.1) (after q'.1) → o.Confined none (J n) →
        o.start = q.2.1 → |(o.finish:ℝ)-q'.2.1| ≤ 1 → -R ≤ o.cost v)
    (hp : Tubed a s J (n+1) Y p) (hi : p.start = x₀) :
    ∃ m ≤ n, V m-L-2*M m-R ≤ p.cost v := by
  have hf : a+((n+1:ℕ):ℝ)*s = a+n*s+s := by push_cast; ring
  have ha := hp.1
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
  have hsite {c : Layer} (hc : IsLayer none c) (h₁ : b ≤ c) (h₂ : c ≤ e) :
      ∀ k ≤ n, before (a+k*s) ≤ c → c ≤ before (a+k*s+s) → p.site c ∈ J k :=
    fun k hk => hp.2 k (Nat.lt_succ_of_le hk) c
      ⟨hc,ha.2.1.trans_le h₁,h₂.trans_eq ha.2.2.symm⟩
  have hplain {m : ℕ} (hm : m ≤ n) {c d : Layer} (hc : IsLayer none c) (hd : IsLayer none d)
      (h₀ : before (a+((m:ℝ)-1)*s) ≤ c) (h₁ : b ≤ c) (h₂ : c ≤ d) (h₃ : d ≤ e)
      (hu : Unused N p c d) : -M m ≤ (p.restrict c d).cost v := by
    refine old m hm c d hc hd h₀ h₁ h₃ _ (h.old cut ha.1 hc hd (hwi h₁ h₂ h₃) hu) ?_
    intro k hk h₄ h₅
    rw [(splice_restrict cut ha.1 hc hd (hwi h₁ h₂ h₃)).2.1]
    exact hsite hc h₁ (h₂.trans h₃) k hk h₄ h₅
  have hsplit {c d f : Layer} (hc : IsLayer none c) (hd : IsLayer none d) (hf : IsLayer none f)
      (h₁ : b ≤ c) (h₂ : c ≤ d) (h₃ : d ≤ f) (h₄ : f ≤ e) :=
    splice_cost_split cut ha.1 hc hd hf (hwi h₁ (h₂.trans h₃) h₄) h₂ h₃ v
  have hall : p.cost v = (p.restrict b e).cost v := by
    have := Diameter.splice_cost cut ha.1 hbl hel (hwi le_rfl (hbc.trans hce) le_rfl) v
    rw [ha.2.1,ha.2.2,splice_cost_zero cut ha.1 ⟨hbl,ha.2.1.le,(hbc.trans hce).trans_eq
      ha.2.2.symm⟩,splice_cost_zero cut ha.1 ⟨hel,ha.2.1.trans_le (hbc.trans hce),
      ha.2.2.symm.le⟩] at this
    linarith
  -- the part through the last added launch before the last panel
  obtain ⟨m,hm,c,hc,h₁,h₂,h₃,hu,hcost⟩ : ∃ m ≤ n, ∃ c, IsLayer none c ∧ b ≤ c ∧ c ≤ c₀ ∧
      before (a+((m:ℝ)-1)*s) ≤ c ∧ Unused N p c c₀ ∧
        V m-L ≤ (p.restrict b c).cost v := by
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
        (hsite hal hba (h₂.trans hce) m hm.le hma hae)
        (by
          have := Count.Exc.step cut ha.1 (ha.2.1.trans_le h₁)
            ((h₂.trans hce).trans_eq ha.2.2.symm)
          rwa [h₃] at this)
      obtain ⟨w,hw,hw₁,hw₂,hw₃⟩ := tubed_leave (v := v) cut hs.le hp (hm.trans n.lt_succ_self) hal
        hma hae hr hj hr₁.symm
      refine ⟨m+1,hm,after q.1,hal,hba,h₂,?_,hu,?_⟩
      · refine le_trans (Interior.cyl_before ?_) hma
        push_cast; linarith
      · have := best (m+1) (Nat.succ_pos m) hm w hw (hw₁.trans hi) (hw₂.trans hr₂)
        linarith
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
    have so := (cut.1 p none ha.1 _ _ hl₁ hl₂ (hwi (h₁.trans hc₁) hc₂ h₈)).2
    have k₃ := new q hq q' hq' (Interior.time_mono h₄) hqq (lt_of_after_le h₈) _ ho
      (fun d hd => by
        have hd₁ : before q.1 ≤ d := ho.2.1.symm.trans_le hd.2.1
        have hd₂ : d ≤ after q'.1 := hd.2.2.trans_eq ho.2.2
        rw [so d ⟨hd₁,hd₂⟩]
        exact hsite hd.1 ((h₁.trans hc₁).trans hd₁) (hd₂.trans h₈) n le_rfl
          (h₄.trans hd₁) (hd₂.trans h₈)) (ho₁.trans h₆) (by
        have := Count.Exc.step cut ha.1 (ha.2.1.trans_le (hbc.trans h₇))
          (h₈.trans_eq ha.2.2.symm)
        rwa [h₉,← ho₂] at this)
    linarith

end TetrominoDeposition.Shells.Lines
