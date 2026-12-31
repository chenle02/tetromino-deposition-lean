/-
Le Chen. T:sh-order, I12e. At a single imposed ring, Cross accounts for a stay or either
paid move. Adapted from Exchange.WindowsInsert. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofTop

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (instant_layer instant_eq required_plain)

variable {X : Cell.AxisZ} {T ρ : ℝ} {l i x : ℤ} {p : History}

lemma one_pay {d : Decision} (hs : p.steps = [d]) (ht : d.tag = some (l,true))
    (ha : d.Allowed) : pay p = if d.move = 0 then 1 else 3/4 := by
  have hw : ∀ j ∈ Graphical.readers (Cell.cell true),
      Graphical.weight (1,true) 0 j = if j = 0 then 4 else 3 := by decide
  rw [Decision.Allowed,ht] at ha
  simp [pay,Bar.historyReward,hs,Bar.actionReward,ht,hw d.move ha]
  split_ifs <;> norm_num

lemma instant_cross (hX : ∀ i e, Launch X T (i,e) ↔ i = l ∧ e = true)
    (hp : p.Across X none (before T) (Shells.after T)) : Cross l p.start p.finish (pay p) := by
  obtain ⟨hv,h1,h2⟩ := hp
  have s0 : p.site (before T) = p.start := h1 ▸ CuttingPlanarity.site_initial hv
  have hd (d : Decision) (h : d ∈ p.steps) : d.post = Shells.after T ∧ d.tag = some (l,true) ∧
      p.start = l ∧ d.Allowed := by
    obtain ⟨k1,k2,a,ha,hr⟩ := hv.2.2.2.2.1 d h
    obtain ⟨t,e,h3,rfl,h5,h6⟩ := required_plain.mp hr
    rw [h1] at ha
    rw [h5,h2] at k2
    obtain rfl := instant_eq ha k2
    rw [s0] at h3 h6
    obtain ⟨h7,rfl⟩ := (hX _ _).mp h3
    exact ⟨h5,by rw [h6,h7],h7,k1⟩
  cases hs : p.steps with
  | nil =>
    obtain ⟨e1,e2⟩ := empty_history hs
    have hne : p.start ≠ l := by
      intro e
      obtain ⟨d,hd,-⟩ := hv.2.2.2.2.2 (before T) (Shells.after T) _ h1.le h2.ge
        (required_plain.mpr ⟨T,true,(hX _ _).mpr ⟨s0.trans e,rfl⟩,rfl,rfl,rfl⟩)
      rw [hs] at hd
      exact absurd hd List.not_mem_nil
    exact .inl ⟨e1.symm,by rw [e1,e2,ite_eq_right hne]⟩
  | cons d L =>
    obtain ⟨d1,d2,d3,d4⟩ := hd d (by simp [hs])
    have hL : L = [] := by
      cases L with
      | nil => rfl
      | cons c L =>
        have hw := hv.2.2.2.1
        rw [hs] at hw
        have := (List.pairwise_cons.mp hw).1 c List.mem_cons_self
        rw [d1,(hd c (by simp [hs])).1] at this
        exact absurd this (lt_irrefl _)
    subst hL
    have hf : p.finish = p.start + d.move := by
      simp [History.finish,History.site,History.word,hs,h2,d1,Cell.tracedSites]
    have hw := one_pay hs d2 d4
    rw [Decision.Allowed,d2] at d4
    replace d4 : d.move ∈ Graphical.readers (Cell.cell true) := d4
    rw [(Cell.cell_data true).2.1] at d4
    simp only [ite_true,Finset.mem_insert,Finset.mem_singleton] at d4
    rcases d4 with k | k | k
    · exact .inr ⟨d3,.inl (by rw [hf,k,d3]; ring),by rw [hw,k]; simp⟩
    · exact .inl ⟨by rw [hf,k,add_zero],by rw [hw,hf,k,d3]; simp⟩
    · exact .inr ⟨d3,.inr (by rw [hf,k,d3]),by rw [hw,k]; simp⟩

/-- Each such step is a path. -/
lemma cross_instant (hX : ∀ i e, Launch X T (i,e) ↔ i = l ∧ e = true) (h : Cross l i x ρ) :
    ∃ p, Endpoints X none (before T) (Shells.after T) i x p ∧ pay p = ρ := by
  by_cases k : i = l
  · subst k
    have hm : x-i = -1 ∨ x-i = 0 ∨ x-i = 1 := by have := h.near; omega
    let p : History := ⟨before T,Shells.after T,i,[⟨Shells.after T,some (i,true),x-i⟩]⟩
    have s0 : p.site (before T) = i := by
      simp [p,History.site,History.word,Cell.tracedSites,instant_layer.not_ge]
    have ha : x-i ∈ Graphical.readers (Cell.cell true) := by
      rw [(Cell.cell_data true).2.1]
      rcases hm with k | k | k <;> rw [k] <;> simp
    refine ⟨p,⟨⟨⟨.inl rfl,.inr (.inl rfl),instant_layer.le,by simp [p],?_,?_⟩,rfl,rfl⟩,rfl,?_⟩,?_⟩
    · intro d hd
      obtain rfl := List.mem_singleton.mp hd
      exact ⟨ha,le_rfl,before T,le_rfl,required_plain.mpr
        ⟨T,true,(hX _ _).mpr ⟨s0,rfl⟩,rfl,rfl,by rw [s0]⟩⟩
    · intro a c z h1 h2 hr
      obtain ⟨t,e,h3,rfl,rfl,rfl⟩ := required_plain.mp hr
      obtain rfl := instant_eq h1 h2
      obtain ⟨h5,rfl⟩ := (hX _ _).mp h3
      exact ⟨_,List.mem_singleton_self _,rfl,by rw [h5]⟩
    · simp [p,History.finish,History.site,History.word,Cell.tracedSites]
    · have hw : pay p = if x-i = 0 then 1 else 3/4 :=
        one_pay (d := ⟨Shells.after T,some (i,true),x-i⟩) rfl rfl ha
      rw [hw]
      rcases h with ⟨h,h'⟩ | ⟨-,h,h'⟩
      · rw [h',h]; simp
      · have : ¬ (x-i = 0) := by omega
        rw [h',ite_eq_right this]
  · obtain ⟨rfl,h'⟩ : i = x ∧ ρ = 0 := by
      rcases h with ⟨h,h'⟩ | ⟨h,-⟩
      · exact ⟨h,by rw [h',ite_eq_right (h ▸ k)]⟩
      · exact absurd h k
    refine ⟨⟨before T,Shells.after T,i,[]⟩,⟨⟨⟨.inl rfl,.inr (.inl rfl),instant_layer.le,.nil,
      by simp,?_⟩,rfl,rfl⟩,rfl,(empty_history rfl).1⟩,by rw [(empty_history rfl).2,h']⟩
    intro a c z h1 h2 hr
    obtain ⟨t,e,h3,rfl,rfl,rfl⟩ := required_plain.mp hr
    obtain rfl := instant_eq h1 h2
    exact absurd ((hX _ _).mp h3).1 k

end TetrominoDeposition.Sh.Upright.Windows
