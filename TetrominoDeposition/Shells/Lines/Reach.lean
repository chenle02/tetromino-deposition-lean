/-
Le Chen. Least costs in a tube, panel by panel. The tube has the sites J n on the panel
n. The test on the best reward up to each panel is measurable and local. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.GainLinks
public import TetrominoDeposition.Shells.Lines.Request
public import TetrominoDeposition.Shells.Interior.CylSlice

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Shells.Lines

open Cell (AxisZ Tag)
open Diameter (Region)
open GainLinks (Links links_read)

variable {a s v : ℝ} {J : ℕ → Set ℤ} {x₀ : ℤ} {X Y : AxisZ} {n : ℕ} {y : ℤ} {k : ℤ}

/-- Site y is reached from x₀ at the end of n panels, in the tube, with reward at least k. -/
def Reach (a s v : ℝ) (J : ℕ → Set ℤ) (x₀ : ℤ) : ℕ → ℤ → ℤ → AxisZ → Prop
  | 0, y, k, _ => y = x₀ ∧ k ≤ 0
  | n+1, y, k, X => ∃ z i : ℤ, Reach a s v J x₀ n z i X ∧
      Links (a+n*s) s v (v*s-(k-i:ℤ)) {z} {y} (J n) X

theorem reach_read (a s v : ℝ) (J : ℕ → Set ℤ) (x₀ : ℤ) (n : ℕ) (y k : ℤ) :
    ∃ A, Reads (Reach a s v J x₀ n y k) A := by
  induction n generalizing y k with
  | zero => exact ⟨{_X | y = x₀ ∧ k ≤ 0},MeasurableSet.const _,fun X _ => Iff.rfl⟩
  | succ n ih =>
    choose A hA using ih
    choose B hB using fun z i : ℤ =>
      links_read (a+n*s) s v (v*s-(k-i:ℤ)) {z} {y} (J n)
    refine ⟨⋃ z, ⋃ i, A z i ∩ B z i,MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun i =>
      (hA z i).1.inter (hB z i).1,fun X hX => ?_⟩
    simp only [mem_iUnion,mem_inter_iff,(hA _ _).2 X hX,(hB _ _).2 X hX]
    rfl

theorem links_agree {t h r : ℝ} {I I' W : Set ℤ}
    (he : ∀ u ∈ Icc t (t+h), ∀ z : Tag, z.1 ∈ W → (Launch X u z ↔ Launch Y u z))
    (hx : Links t h v r I I' W X) : Links t h v r I I' W Y := by
  intro i hi j hj
  obtain ⟨p,⟨hp,hc⟩,hh⟩ := hx i hi j hj
  exact ⟨p,⟨Interior.cyl_persist hp hc fun u hu z hz => he u hu z hz,hc⟩,hh⟩

/-- Only the clocks of the tube up to the end of the panel n count. -/
theorem reach_agree (he : ∀ m < n, ∀ u ∈ Icc (a+m*s) (a+m*s+s), ∀ z : Tag, z.1 ∈ J m →
      (Launch X u z ↔ Launch Y u z)) (h : Reach a s v J x₀ n y k X) :
    Reach a s v J x₀ n y k Y := by
  induction n generalizing y k with
  | zero => exact h
  | succ n ih =>
    obtain ⟨z,i,h₁,h₂⟩ := h
    exact ⟨z,i,ih (fun m hm => he m (hm.trans n.lt_succ_self)) h₁,
      links_agree (he n n.lt_succ_self) h₂⟩

theorem reach_down {j : ℤ} (hj : j ≤ k) (h : Reach a s v J x₀ n y k X) :
    Reach a s v J x₀ n y j X := by
  cases n with
  | zero => exact ⟨h.1,hj.trans h.2⟩
  | succ n =>
    obtain ⟨z,i,h₁,h₂⟩ := h
    refine ⟨z,i,h₁,fun u hu w hw => ?_⟩
    obtain ⟨p,hp,h₃,h₄,h₅⟩ := h₂ u hu w hw
    have : (j:ℝ) ≤ k := by exact_mod_cast hj
    refine ⟨p,hp,h₃,h₄,h₅.trans ?_⟩
    push_cast
    linarith

/-- A path across the first n panels in the tube. -/
def Tubed (a s : ℝ) (J : ℕ → Set ℤ) (n : ℕ) (X : AxisZ) (p : History) : Prop :=
  p.Across X none (before a) (before (a+n*s)) ∧
    ∀ m < n, ∀ c, p.On none c → before (a+m*s) ≤ c → c ≤ before (a+m*s+s) → p.site c ∈ J m

theorem tubed_cost {p : History} (hp : Tubed a s J n X p) : p.cost v = v*(n*s)-p.reward := by
  rw [History.cost,History.duration,hp.1.2.1,hp.1.2.2]
  change v*((a+n*s)-a)-_ = _
  ring

theorem reach_iff (hc : Cutting X) (hs : 0 ≤ s) :
    Reach a s v J x₀ n y k X ↔
      ∃ p, Tubed a s J n X p ∧ p.start = x₀ ∧ p.finish = y ∧ k ≤ p.reward := by
  induction n generalizing y k with
  | zero =>
    constructor
    · rintro ⟨rfl,hk⟩
      let c := before a
      have hl : IsLayer none c := .inl rfl
      refine ⟨⟨c,c,y,[]⟩,⟨⟨⟨hl,hl,le_rfl,List.Pairwise.nil,fun _ h => (List.not_mem_nil h).elim,?_⟩,
        rfl,by simp [c]⟩,fun m hm => (Nat.not_lt_zero m hm).elim⟩,rfl,?_,?_⟩
      · intro d e z hd he hr
        obtain ⟨t,g,-,rfl,rfl,-⟩ := Diameter.splice_required.mp hr
        exact ((Diameter.splice_before_lt_after t).not_ge (he.trans hd)).elim
      · simp [History.finish,History.site,History.word,Cell.tracedSites]
      · simpa [History.reward] using hk
    · rintro ⟨p,hp,h₁,h₂,h₃⟩
      have he : p.last = p.first := by
        rw [hp.1.2.1,hp.1.2.2,Nat.cast_zero,zero_mul,add_zero]
      have hn : p.steps = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun d hd => ?_
        obtain ⟨_,hb,c,hc',hr⟩ := hp.1.1.2.2.2.2.1 d hd
        obtain ⟨t,g,-,rfl,hr,-⟩ := Diameter.splice_required.mp hr
        exact (Diameter.splice_before_lt_after t).not_ge
          (hr.symm.trans_le (hb.trans (he.trans_le hc')))
      constructor
      · rw [← h₂,← h₁]
        simp [History.finish,History.site,History.word,hn,Cell.tracedSites]
      · simpa [History.reward,hn] using h₃
  | succ n ih =>
    have hf : a+((n+1:ℕ):ℝ)*s = a+n*s+s := by push_cast; ring
    have hle (m : ℕ) (hm : m < n) : before (a+m*s+s) ≤ before (a+n*s) := by
      refine Interior.cyl_before ?_
      have : (m:ℝ)+1 ≤ n := by exact_mod_cast hm
      nlinarith
    have hle' : before (a+n*s) ≤ before (a+n*s+s) := Interior.cyl_before (by linarith)
    have h₀ : before a ≤ before (a+n*s) :=
      Interior.cyl_before (le_add_of_nonneg_right (mul_nonneg n.cast_nonneg hs))
    constructor
    · rintro ⟨z,i,h₁,h₂⟩
      obtain ⟨p,hp,h₃,h₄,h₅⟩ := ih.mp h₁
      obtain ⟨q,⟨hq,hj⟩,h₆,h₇,h₈⟩ := h₂ z rfl y rfl
      have he := h₄.trans h₆.symm
      obtain ⟨h₉,h₁₀⟩ := Diameter.splice_two hc hp.1 hq he
      obtain ⟨hl,hr⟩ := Selected.joined_sites hc hp.1 hq he
      refine ⟨p.join q,⟨by rw [hf]; exact h₉,fun m hm c hcc hc₁ hc₂ => ?_⟩,h₃,h₁₀.trans h₇,?_⟩
      · have hcf : before a ≤ c := h₉.2.1.symm.trans_le hcc.2.1
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
        · have hh := hc₂.trans (hle m hm)
          rw [hl c ⟨hcf,hh⟩]
          exact hp.2 m hm c ⟨hcc.1,hp.1.2.1.trans_le hcf,hh.trans_eq hp.1.2.2.symm⟩ hc₁ hc₂
        · rw [hr c ⟨hc₁,hc₂⟩]
          exact hj c ⟨hcc.1,hq.2.1.trans_le hc₁,hc₂.trans_eq hq.2.2.symm⟩
      · rw [ForceEvent.across_cost hq] at h₈
        have h₁₁ : v*(time (before (a+n*s+s))-time (before (a+n*s))) = v*s := by
          change v*((a+n*s+s)-(a+n*s)) = _
          ring
        rw [h₁₁] at h₈
        have h₁₂ : ((k-i:ℤ):ℝ) ≤ q.reward := by linarith
        have h₁₃ : k-i ≤ q.reward := by exact_mod_cast h₁₂
        rw [Diameter.splice_join_reward]
        omega
    · rintro ⟨p,hp,h₁,h₂,h₃⟩
      have ha := hp.1
      rw [hf] at ha
      have hl : IsLayer none (before (a+n*s)) := .inl rfl
      have hr : IsLayer none (before (a+n*s+s)) := .inl rfl
      have hw : p.Within (before a) (before (a+n*s)) :=
        ⟨ha.2.1.le,h₀,hle'.trans_eq ha.2.2.symm⟩
      have hw' : p.Within (before (a+n*s)) (before (a+n*s+s)) :=
        ⟨ha.2.1.trans_le h₀,hle',ha.2.2.symm.le⟩
      obtain ⟨hu,hu₁,hu₂⟩ := Diameter.splice_restrict hc ha.1 (.inl rfl) hl hw
      obtain ⟨hv,hv₁,hv₂⟩ := Diameter.splice_restrict hc ha.1 hl hr hw'
      have su := (hc.1 p none ha.1 _ _ (.inl rfl) hl hw).2
      have sv := (hc.1 p none ha.1 _ _ hl hr hw').2
      have hrw := Diameter.splice_reward_cut hc ha.1 (a := before (a+n*s))
        ⟨hl,hw'.1,hw.2.2⟩
      rw [ha.2.1,ha.2.2] at hrw
      have hs₀ : p.site (before a) = x₀ := by
        rw [← ha.2.1,← Diameter.splice_start hc ha.1,h₁]
      have hs₁ : p.site (before (a+n*s+s)) = y := by
        rw [← ha.2.2]; exact h₂
      refine ⟨p.site (before (a+n*s)),(p.restrict (before a) (before (a+n*s))).reward,
        ih.mpr ⟨_,⟨hu,fun m hm c hcc hc₁ hc₂ => ?_⟩,hu₁.trans hs₀,hu₂,le_rfl⟩,?_⟩
      · have hcf : before a ≤ c := hu.2.1.symm.trans_le hcc.2.1
        have hcl : c ≤ before (a+n*s) := hcc.2.2.trans_eq hu.2.2
        rw [su c ⟨hcf,hcl⟩]
        exact hp.2 m (hm.trans n.lt_succ_self) c
          ⟨hcc.1,ha.2.1.trans_le hcf,(hcl.trans hle').trans_eq ha.2.2.symm⟩ hc₁ hc₂
      · rintro _ rfl _ rfl
        refine ⟨_,⟨hv,fun c hcc => ?_⟩,hv₁,hv₂.trans hs₁,?_⟩
        · have hc₁ : before (a+n*s) ≤ c := hv.2.1.symm.trans_le hcc.2.1
          have hc₂ : c ≤ before (a+n*s+s) := hcc.2.2.trans_eq hv.2.2
          rw [sv c ⟨hc₁,hc₂⟩]
          exact hp.2 n n.lt_succ_self c
            ⟨hcc.1,ha.2.1.trans_le (h₀.trans hc₁),hc₂.trans_eq ha.2.2.symm⟩ hc₁ hc₂
        · rw [ForceEvent.across_cost hv]
          have h₁₁ : v*(time (before (a+n*s+s))-time (before (a+n*s))) = v*s := by
            change v*((a+n*s+s)-(a+n*s)) = _
            ring
          rw [h₁₁]
          have h₁₂ : k-(p.restrict (before a) (before (a+n*s))).reward ≤
            (p.restrict (before (a+n*s)) (before (a+n*s+s))).reward := by omega
          have : ((k-(p.restrict (before a) (before (a+n*s))).reward:ℤ):ℝ) ≤
            (p.restrict (before (a+n*s)) (before (a+n*s+s))).reward := by exact_mod_cast h₁₂
          linarith

end TetrominoDeposition.Shells.Lines
