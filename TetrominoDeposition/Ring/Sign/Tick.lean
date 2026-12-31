/-
Le Chen. One tick keeps the smaller ring below the larger one on an interval. For T:ring-sign,
Steps 2 and 3: Book, Chapter 13. The threshold is that of L:jar-cut.
-/
module

public import TetrominoDeposition.Ring.Sign.Pairing
public import TetrominoDeposition.EveryJar.CutTarget

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Ring.Sign

open Graphical EveryJar

variable {L : ℕ}

/-- On the L sites that end at k the larger ring is ahead by b. -/
def Cut (k : ℤ) (η : ZMod L → ℤ) (ξ : ZMod (L+1) → ℤ) (b : ℤ) : Prop :=
  ∀ x : ℤ, k - L < x → x ≤ k → η x + b ≤ ξ x

lemma readers_span : ∀ g : Mark, ∀ c ∈ readers g, -1 ≤ c ∧ c ≤ Landing.width g := by decide

lemma foot_span : ∀ g : Mark, ∀ j ∈ footprint g, 0 ≤ j ∧ j < Landing.width g := by decide

lemma foot_full (g : Mark) {j : ℤ} (h₀ : 0 ≤ j) (h : j < Landing.width g) : j ∈ footprint g := by
  have hw : ∀ g : Mark, ∀ j ∈ Finset.Icc (0:ℤ) 3, j < Landing.width g → j ∈ footprint g := by
    decide
  have hb : ∀ g : Mark, Landing.width g ≤ 4 := by decide
  exact hw g j (Finset.mem_Icc.mpr ⟨h₀, by have := hb g; omega⟩) h

lemma width_pos : ∀ g : Mark, 0 < Landing.width g := by decide

/-- The threshold of L:jar-cut for the periodic scores. -/
def turn (η : ZMod L → ℤ) (k : ℤ) (g : Mark) : ℤ :=
  jarThreshold g (fun x => ((η x : ℤ) : WithBot ℤ)) k

/-- Every common anchor has a best departure among the L sites. -/
lemma common_winner (hc : CutChoice) (η : ZMod L → ℤ) (k : ℤ) {g : Mark}
    (hw : Landing.width g < L) {a : ℤ} (hl : turn η k g - L ≤ a) (hr : a < turn η k g) :
    ∃ j ∈ footprint g, k - L < a + j ∧ a + j ≤ k ∧
      ∀ i ∈ footprint g, η (a + i : ℤ) + jarPeak g i ≤ η (a + j : ℤ) + jarPeak g j := by
  obtain ⟨hs, -, hwin⟩ := hc g k
  let Q : JarBoard := fun x => ((η x : ℤ) : WithBot ℤ)
  obtain ⟨hr₁, hr₂⟩ := hs Q
  change k - (Landing.width g : ℤ) + 2 ≤ turn η k g at hr₁
  change turn η k g ≤ k + 1 at hr₂
  have le (a i : ℤ) (hi : i ∈ footprint g) :
      Q (a + i) + (jarPeak g i : WithBot ℤ) ≤ jarDepart g Q a :=
    Finset.le_sup (f := fun j => Q (a + j) + (jarPeak g j : WithBot ℤ)) hi
  have h0 : (0:ℤ) ∈ footprint g := foot_full g le_rfl (by exact_mod_cast width_pos g)
  have fin (a : ℤ) : jarDepart g Q a ≠ ⊥ := by
    intro h
    have := le a 0 h0
    rw [h, le_bot_iff] at this
    exact WithBot.coe_ne_bot (a := η ((a + 0 : ℤ) : ZMod L) + jarPeak g 0) this
  have best {a j : ℤ} (he : Q (a + j) + (jarPeak g j : WithBot ℤ) = jarDepart g Q a) (i : ℤ)
      (hi : i ∈ footprint g) : η (a + i : ℤ) + jarPeak g i ≤ η (a + j : ℤ) + jarPeak g j := by
    have := le a i hi
    rw [← he] at this
    exact WithBot.coe_le_coe.mp this
  by_cases ha : a ≤ k - L
  · obtain ⟨j, hj, hk, he⟩ := (hwin Q (a + L) (fin _)).2 (show turn η k g ≤ a + L by omega)
    obtain ⟨h₀, h₁⟩ := foot_span g j hj
    refine ⟨j, hj, by omega, by omega, fun i hi => ?_⟩
    have := best he i hi
    simpa only [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero] using this
  · obtain ⟨j, hj, hk, he⟩ := (hwin Q a (fin _)).1 hr
    obtain ⟨h₀, h₁⟩ := foot_span g j hj
    exact ⟨j, hj, by omega, hk, best he⟩

/-- Move the interval over the sites that were raised on the smaller ring. -/
lemma slide {k s d e : ℤ} (hs : k - L < s ∧ s ≤ k) (hd : d ≤ s) (he : s ≤ e) (hl : e - d < L)
    (η η' : ZMod L → ℤ)
    (off : ∀ x : ℤ, (∀ y, d ≤ y → y ≤ e → (y : ZMod L) ≠ x) → η' x ≤ η x) :
    ∃ k' : ℤ, ∀ (ξ ξ' : ZMod (L+1) → ℤ) (b : ℤ), Cut k η ξ b → (∀ x, ξ x ≤ ξ' x) →
      (∀ x : ℤ, d ≤ x → x ≤ e → η' x + b ≤ ξ' x) → Cut k' η' ξ' b := by
  refine ⟨min (max k e) (d + L - 1), fun ξ ξ' b hk up low x hx₁ hx₂ => ?_⟩
  by_cases hx : d ≤ x ∧ x ≤ e
  · exact low x hx.1 hx.2
  have h₁ : k - L < x ∧ x ≤ k := by omega
  have h₂ : η' x ≤ η x := by
    refine off x fun y hy₁ hy₂ h => hx ?_
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h
    obtain ⟨t, ht⟩ := h
    have : t = 0 := by
      by_contra h0
      rcases lt_or_gt_of_ne h0 with h0 | h0
      · have : (L:ℤ) * t ≤ L * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · have : (L:ℤ) * 1 ≤ L * t := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    subst this
    have : x = y := by simpa [sub_eq_zero] using ht
    omega
  have := hk x h₁.1 h₁.2
  have := up x
  omega

/-- **A common launch keeps the comparison** (Step 3). The new interval depends on the
smaller ring only. -/
theorem common_tick (hc : CutChoice) (η : ZMod L → ℤ) (k : ℤ) {g : Mark}
    (hw : Landing.width g < L) {a : ℤ} (hl : turn η k g - L ≤ a) (hr : a < turn η k g) :
    ∃ k' : ℤ, ∀ (ξ : ZMod (L+1) → ℤ) (b : ℤ), Cut k η ξ b →
      Cut k' (pullBack η ((a : ZMod L), g)) (pullBack ξ ((a : ZMod (L+1)), g)) b := by
  obtain ⟨j₀, hj₀, hs₁, hs₂, best⟩ := common_winner hc η k hw hl hr
  obtain ⟨hj₁, hj₂⟩ := foot_span g j₀ hj₀
  let off : ℤ → ℤ := fun c => η (a + j₀ : ℤ) + weight g j₀ c
  have hoff (i c : ℤ) (hi : i ∈ footprint g) : η (a + i : ℤ) + weight g i c ≤ off c := by
    have := best i hi
    unfold off weight
    unfold jarPeak at this
    omega
  -- the update of the smaller ring
  have small (x : ℤ) (t : ℤ) (h₀ : η x ≤ t)
      (h : ∀ c ∈ readers g, ((a + c : ℤ) : ZMod L) = x → off c ≤ t) :
      pullBack η ((a : ZMod L), g) x ≤ t := by
    refine pull_le.mpr ⟨h₀, fun j hj c hc e => ?_⟩
    have := hoff j c hj
    push_cast at this
    exact this.trans (h c hc (by push_cast; exact e))
  -- the update of the larger ring
  have large (ξ : ZMod (L+1) → ℤ) (b : ℤ) (hk : Cut k η ξ b) (c : ℤ) (hc : c ∈ readers g) :
      off c + b ≤ pullBack ξ ((a : ZMod (L+1)), g) (a + c : ℤ) := by
    have h₁ := pull_offer ξ (a := ((a : ZMod (L+1)), g)) hj₀ hc
    have h₂ := hk (a + j₀) hs₁ hs₂
    unfold off
    push_cast at h₁ h₂ ⊢
    omega
  have raise (c : ℤ) (h : c ∈ footprint g) : c ∈ readers g ∧ η (a + c : ℤ) < off c := by
    obtain ⟨h₁, h₂, _⟩ := step_bounds g c h
    have := hoff c c h
    exact ⟨h₁, by omega⟩
  let w : ℤ := Landing.width g
  have hw' : w < L := by unfold w; exact_mod_cast hw
  have hw₀ : 0 < w := by unfold w; exact_mod_cast width_pos g
  let good : ℤ → Prop := fun c => c ∈ readers g ∧ η (a + c : ℤ) < off c
  have inside {c : ℤ} (h₀ : 0 ≤ c) (h : c < w) : good c := raise c (foot_full g h₀ h)
  -- the raised interval, with one of two exterior sites dropped when they coincide
  obtain ⟨d, e, hd, he, hlen, hgood, hdrop⟩ : ∃ d e : ℤ, d ≤ 0 ∧ w - 1 ≤ e ∧ e - d < L ∧
      (∀ c, d ≤ c → c ≤ e → good c ∧
        ∀ c' ∈ readers g, ((a + c' : ℤ) : ZMod L) = (a + c : ℤ) → off c' ≤ off c) ∧
      ∀ c, good c → ∃ y, d ≤ y ∧ y ≤ e ∧ ((a + y : ℤ) : ZMod L) = (a + c : ℤ) := by
    -- two readers with one residue
    have same {c c' : ℤ} (h : c ∈ readers g) (h' : c' ∈ readers g)
        (e : ((a + c' : ℤ) : ZMod L) = (a + c : ℤ)) :
        c' = c ∨ (w + 1 = L ∧ ((c = -1 ∧ c' = w) ∨ (c = w ∧ c' = -1))) := by
      obtain ⟨h₁, h₂⟩ := readers_span g c h
      obtain ⟨h₃, h₄⟩ := readers_span g c' h'
      rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at e
      obtain ⟨t, ht⟩ := e
      change c ≤ w at h₂
      change c' ≤ w at h₄
      have : t = 0 ∨ t = 1 ∨ t = -1 := by
        by_contra! hn
        rcases (show t ≤ -2 ∨ 2 ≤ t by omega) with h0 | h0
        · have : (L:ℤ) * t ≤ L * (-2) := mul_le_mul_of_nonneg_left h0 (by omega)
          omega
        · have : (L:ℤ) * 2 ≤ L * t := mul_le_mul_of_nonneg_left h0 (by omega)
          omega
      rcases this with rfl | rfl | rfl <;> omega
    have wrap (hL : w + 1 = L) : ((a + w : ℤ) : ZMod L) = (a + (-1) : ℤ) := by
      have : ((L : ℤ) : ZMod L) = 0 := by simp
      rw [← hL] at this
      push_cast at this ⊢
      linear_combination this
    by_cases hm : good (-1) <;> by_cases hp : good w
    · by_cases hL : w + 1 = L
      · by_cases hb : off w ≤ off (-1)
        · refine ⟨-1, w - 1, by omega, le_rfl, by omega, fun c h₁ h₂ => ?_, fun c hc => ?_⟩
          · have gc : good c := by
              rcases (show c = -1 ∨ 0 ≤ c by omega) with rfl | h
              · exact hm
              · exact inside h (by omega)
            refine ⟨gc, fun c' hc' e => ?_⟩
            rcases same gc.1 hc' e with rfl | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact le_rfl
            · exact hb
            · omega
          · obtain ⟨h₁, h₂⟩ := readers_span g c hc.1
            change c ≤ w at h₂
            rcases (show c = w ∨ c ≤ w - 1 by omega) with rfl | h
            · exact ⟨-1, le_rfl, by omega, (wrap hL).symm⟩
            · exact ⟨c, h₁, h, rfl⟩
        · refine ⟨0, w, le_rfl, by omega, by omega, fun c h₁ h₂ => ?_, fun c hc => ?_⟩
          · have gc : good c := by
              rcases (show c = w ∨ c < w by omega) with rfl | h
              · exact hp
              · exact inside h₁ h
            refine ⟨gc, fun c' hc' e => ?_⟩
            rcases same gc.1 hc' e with rfl | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact le_rfl
            · omega
            · omega
          · obtain ⟨h₁, h₂⟩ := readers_span g c hc.1
            change c ≤ w at h₂
            rcases (show c = -1 ∨ 0 ≤ c by omega) with rfl | h
            · exact ⟨w, by omega, le_rfl, wrap hL⟩
            · exact ⟨c, h, h₂, rfl⟩
      · refine ⟨-1, w, by omega, by omega, by omega, fun c h₁ h₂ => ?_, fun c hc => ?_⟩
        · have gc : good c := by
            rcases (show c = -1 ∨ c = w ∨ (0 ≤ c ∧ c < w) by omega) with rfl | rfl | h
            · exact hm
            · exact hp
            · exact inside h.1 h.2
          refine ⟨gc, fun c' hc' e => ?_⟩
          rcases same gc.1 hc' e with rfl | ⟨h, _⟩
          · exact le_rfl
          · exact (hL h).elim
        · exact ⟨c, (readers_span g c hc.1).1, (readers_span g c hc.1).2, rfl⟩
    · refine ⟨-1, w - 1, by omega, le_rfl, by omega, fun c h₁ h₂ => ?_, fun c hc => ?_⟩
      · have gc : good c := by
          rcases (show c = -1 ∨ 0 ≤ c by omega) with rfl | h
          · exact hm
          · exact inside h (by omega)
        refine ⟨gc, fun c' hc' e => ?_⟩
        rcases same gc.1 hc' e with rfl | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact le_rfl
        · have h := not_lt.mp fun h => hp ⟨hc', h⟩
          rw [e] at h
          exact h.trans gc.2.le
        · omega
      · obtain ⟨h₁, h₂⟩ := readers_span g c hc.1
        change c ≤ w at h₂
        refine ⟨c, h₁, ?_, rfl⟩
        by_contra h
        exact hp (by rwa [show w = c by omega])
    · refine ⟨0, w, le_rfl, by omega, by omega, fun c h₁ h₂ => ?_, fun c hc => ?_⟩
      · have gc : good c := by
          rcases (show c = w ∨ c < w by omega) with rfl | h
          · exact hp
          · exact inside h₁ h
        refine ⟨gc, fun c' hc' e => ?_⟩
        rcases same gc.1 hc' e with rfl | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact le_rfl
        · omega
        · have h := not_lt.mp fun h => hm ⟨hc', h⟩
          rw [e] at h
          exact h.trans gc.2.le
      · obtain ⟨h₁, h₂⟩ := readers_span g c hc.1
        refine ⟨c, ?_, h₂, rfl⟩
        by_contra h
        exact hm (by rwa [show (-1:ℤ) = c by omega])
    · refine ⟨0, w - 1, le_rfl, le_rfl, by omega, fun c h₁ h₂ => ?_, fun c hc => ?_⟩
      · have gc : good c := inside h₁ (by omega)
        refine ⟨gc, fun c' hc' e => ?_⟩
        rcases same gc.1 hc' e with rfl | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact le_rfl
        · omega
        · omega
      · obtain ⟨h₁, h₂⟩ := readers_span g c hc.1
        change c ≤ w at h₂
        refine ⟨c, ?_, ?_, rfl⟩
        · by_contra h
          exact hm (by rwa [show (-1:ℤ) = c by omega])
        · by_contra h
          exact hp (by rwa [show w = c by omega])
  have hj₂' : j₀ < w := hj₂
  obtain ⟨k', hk'⟩ := slide (d := a + d) (e := a + e) ⟨hs₁, hs₂⟩ (by omega) (by omega) (by omega)
    η (pullBack η ((a : ZMod L), g)) (fun x hx => small x _ le_rfl fun c hc ec => by
      by_contra h
      obtain ⟨y, h₁, h₂, ey⟩ := hdrop c ⟨hc, by rw [ec]; omega⟩
      exact hx (a + y) (by omega) (by omega) (ey.trans ec))
  refine ⟨k', fun ξ b hk => hk' ξ _ b hk (pull_keep ξ _) fun x h₁ h₂ => ?_⟩
  obtain ⟨gc, hb⟩ := hgood (x - a) (by omega) (by omega)
  have h₃ := large ξ b hk (x - a) gc.1
  rw [add_sub_cancel] at h₃
  refine le_trans (add_le_add_left (small x (off (x - a)) ?_ fun c' hc' e => ?_) b) h₃
  · have := gc.2.le
    rwa [add_sub_cancel] at this
  · exact hb c' hc' (by rwa [add_sub_cancel])

/-- A launch on the larger ring alone keeps the comparison and the interval. -/
lemma extra_tick {η : ZMod L → ℤ} {ξ : ZMod (L+1) → ℤ} {k b : ℤ} (h : Cut k η ξ b)
    (a : Letter (L+1)) : Cut k η (pullBack ξ a) b :=
  fun x h₁ h₂ => (h x h₁ h₂).trans (pull_keep ξ a x)

end TetrominoDeposition.Ring.Sign
