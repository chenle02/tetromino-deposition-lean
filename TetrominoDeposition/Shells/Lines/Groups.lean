/-
Le Chen. The cost of a group of added decisions near one line. The best path before the
group, the group and two connections compete with the best path after it. Book, Chapter 16,
E:tt-group.
-/
module

public import TetrominoDeposition.Shells.Lines.Levels

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (splice_before_lt_after)

variable {Y : AxisZ} {a s v : ℝ} {J : ℕ → Set ℤ} {x₀ : ℤ} {K : ℕ} {p q : History}
  {c d e : Layer}

/-- In each of the first K panels the path has its sites in the set of the panel. -/
def Along (a s : ℝ) (J : ℕ → Set ℤ) (K : ℕ) (p : History) : Prop :=
  ∀ m < K, ∀ c, p.On none c → before (a+m*s) ≤ c → c ≤ before (a+m*s+s) → p.site c ∈ J m

theorem along_join (cut : Cutting Y) (hp : p.Across Y none c d) (hq : q.Across Y none d e)
    (hf : p.finish = q.start) (h₁ : Along a s J K p) (h₂ : Along a s J K q) :
    (p.join q).Across Y none c e ∧ (p.join q).start = p.start ∧
      (p.join q).finish = q.finish ∧ (p.join q).cost v = p.cost v+q.cost v ∧
        Along a s J K (p.join q) := by
  obtain ⟨h₃,h₄⟩ := Diameter.splice_two cut hp hq hf
  obtain ⟨hl,hr⟩ := Selected.joined_sites cut hp hq hf
  refine ⟨h₃,rfl,h₄,?_,fun m hm b hb hb₁ hb₂ => ?_⟩
  · have hh := hp.2.2.trans hq.2.1.symm
    rw [History.cost,History.cost,History.cost,Diameter.splice_join_reward,Int.cast_add]
    simp only [History.duration,History.join] at hh ⊢
    rw [hh]
    ring
  · have hu : c ≤ b := h₃.2.1.symm.trans_le hb.2.1
    have hv : b ≤ e := hb.2.2.trans_eq h₃.2.2
    rcases le_total b d with hbd | hbd
    · rw [hl b ⟨hu,hbd⟩]
      exact h₁ m hm b ⟨hb.1,hp.2.1.trans_le hu,hbd.trans_eq hp.2.2.symm⟩ hb₁ hb₂
    · rw [hr b ⟨hbd,hv⟩]
      exact h₂ m hm b ⟨hb.1,hq.2.1.trans_le hbd,hv.trans_eq hq.2.2.symm⟩ hb₁ hb₂

/-- A path in one panel. Its ends are also in the sets of the neighbours. -/
theorem along_panel (cut : Cutting Y) (hs : 0 < s) {m : ℕ} (hp : p.Across Y none c d)
    (h₁ : before (a+m*s) ≤ c) (h₂ : d ≤ before (a+m*s+s)) (hj : p.Confined none (J m))
    (hl : c = before (a+m*s) → ∀ j, j+1 = m → p.start ∈ J j)
    (hr : d = before (a+m*s+s) → m+1 < K → p.finish ∈ J (m+1)) : Along a s J K p := by
  intro j hj' b hb hb₁ hb₂
  have hu : c ≤ b := hp.2.1.symm.trans_le hb.2.1
  have hv : b ≤ d := hb.2.2.trans_eq hp.2.2
  rcases lt_trichotomy j m with hjm | rfl | hjm
  · have hle : (j:ℝ)+1 ≤ m := by exact_mod_cast hjm
    have hb₃ : before (a+j*s+s) ≤ before (a+m*s) := Interior.cyl_before (by nlinarith)
    have hc : c = b := le_antisymm hu ((hb₂.trans hb₃).trans h₁)
    have hc' : c = before (a+m*s) := le_antisymm ((hu.trans hb₂).trans hb₃) h₁
    have hjm' : j+1 = m := by
      by_contra hne
      have h₃ : (j:ℝ)+1+1 ≤ m := by exact_mod_cast lt_of_le_of_ne hjm hne
      have h₄ := Interior.time_mono ((h₁.trans hu).trans hb₂)
      change a+m*s ≤ a+j*s+s at h₄
      nlinarith
    rw [← hc,← hp.2.1,← Diameter.splice_start cut hp.1]
    exact hl hc' j hjm'
  · exact hj b hb
  · have hle : (m:ℝ)+1 ≤ j := by exact_mod_cast hjm
    have hb₃ : before (a+m*s+s) ≤ before (a+j*s) := Interior.cyl_before (by nlinarith)
    have hc : b = d := le_antisymm hv ((h₂.trans hb₃).trans hb₁)
    have hc' : d = before (a+m*s+s) := le_antisymm h₂ ((hb₃.trans hb₁).trans hv)
    have hjm' : j = m+1 := by
      by_contra hne
      have h₃ : (m:ℝ)+1+1 ≤ j := by
        exact_mod_cast lt_of_le_of_ne (Nat.succ_le_of_lt hjm) (Ne.symm hne)
      have h₄ := Interior.time_mono ((hb₁.trans hv).trans h₂)
      change a+j*s ≤ a+m*s+s at h₄
      nlinarith
    rw [hc,← hp.2.2]
    subst hjm'
    exact hr hc' hj'

/-- E:tt-group before the tracking. The part o of a path, from the added launch q in the
panel m through the added launch q' in the panel n, competes for the best cost there. -/
theorem group_lower (cut : Cutting Y) (hs : 0 < s) {y : ℕ → ℤ} {k k' : ℤ} {L : ℝ} {m n : ℕ}
    (hmn : m ≤ n) (h₁ : Best a s v J x₀ m (y m) k Y)
    (h₂ : Best a s v J x₀ (n+1) (y (n+1)) k' Y)
    (hy : ∀ j ≤ n, y j ∈ J j) (hy' : ∀ j ≤ n, y (j+1) ∈ J j) {q q' : ℝ × Tag} {o : History}
    (hqm : q.1 < a+m*s+s) (hqn : a+n*s ≤ q'.1)
    (ho : o.Across Y none (before q.1) (after q'.1)) (hj : Along a s J (n+1) o)
    (enter : ∃ r : History, r.Across Y none (before (a+m*s)) (before q.1) ∧
      r.Confined none (J m) ∧ r.start = y m ∧ r.finish = o.start ∧ r.cost v ≤ L)
    (leave : ∃ r : History, r.Across Y none (after q'.1) (before (a+n*s+s)) ∧
      r.Confined none (J n) ∧ r.start = o.finish ∧ r.finish = y (n+1) ∧ r.cost v ≤ L) :
    (v*((n+1:ℕ)*s)-k')-(v*(m*s)-k)-2*L ≤ o.cost v := by
  obtain ⟨p,hp,hp₁,hp₂,hp₃⟩ := h₁.path cut hs.le
  obtain ⟨r,hr,hrj,hr₁,hr₂,hr₃⟩ := enter
  obtain ⟨w,hw,hwj,hw₁,hw₂,hw₃⟩ := leave
  have ap : Along a s J (n+1) p := by
    intro j hj' b hb hb₁ hb₂
    rcases lt_or_ge j m with hjm | hjm
    · exact hp.2 j hjm b hb hb₁ hb₂
    · have hle : (m:ℝ) ≤ j := by exact_mod_cast hjm
      have hb₃ : before (a+m*s) ≤ before (a+j*s) := Interior.cyl_before (by nlinarith)
      have hv := hb.2.2.trans_eq hp.1.2.2
      have he : b = before (a+m*s) := le_antisymm hv (hb₃.trans hb₁)
      have hjm' : j = m := by
        by_contra hne
        have h₃ : (m:ℝ)+1 ≤ j := by exact_mod_cast lt_of_le_of_ne hjm (Ne.symm hne)
        have h₄ := Interior.time_mono (hb₁.trans hv)
        change a+j*s ≤ a+m*s at h₄
        nlinarith
      rw [he,← hp.1.2.2,hjm']
      have hh := hy m hmn
      rw [← hp₂] at hh
      exact hh
  have ar : Along a s J (n+1) r := by
    refine along_panel cut hs hr le_rfl (Interior.cyl_before hqm.le) hrj ?_ ?_
    · rintro - j rfl
      rw [hr₁]
      exact hy' j (by omega)
    · intro he
      exact absurd (congrArg time he) hqm.ne
  have aw : Along a s J (n+1) w := by
    refine along_panel cut hs hw
      ((Interior.cyl_before hqn).trans (splice_before_lt_after _).le) le_rfl hwj ?_ ?_
    · intro he
      exact absurd he (((Interior.cyl_before hqn).trans_lt (splice_before_lt_after _)).ne')
    · intro _ h
      exact (lt_irrefl _ h).elim
  obtain ⟨h₃,h₄,h₅,h₆,h₇⟩ := along_join (v := v) cut hp.1 hr (hp₂.trans hr₁.symm) ap ar
  obtain ⟨g₃,g₄,g₅,g₆,g₇⟩ := along_join (v := v) cut h₃ ho (h₅.trans hr₂) h₇ hj
  obtain ⟨f₃,f₄,f₅,f₆,f₇⟩ := along_join (v := v) cut g₃ hw (g₅.trans hw₁.symm) g₇ aw
  have hend : a+((n+1:ℕ):ℝ)*s = a+n*s+s := by push_cast; ring
  have := h₂.le cut hs.le ⟨by rw [hend]; exact f₃,f₇⟩ (f₄.trans (g₄.trans (h₄.trans hp₁)))
    (f₅.trans hw₂)
  linarith

end TetrominoDeposition.Shells.Lines
