/-
Le Chen. The steps between the two sides of a cut, under each of the six options.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.WindowsBest
public import TetrominoDeposition.Exchange.WindowsPrice

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Exchange.Windows

open Shells

variable {X : Cell.AxisZ} {o : ZeroOption} {a b : Layer} {i j y : ℤ} {ρ : ℝ} {p : History}

lemma zero_mid : before 0 < between := Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,by decide⟩)
lemma mid_after : between < Shells.after 0 := Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,by decide⟩)
lemma zero_after : before 0 < Shells.after 0 := zero_mid.trans mid_after

lemma cut_silent (X : Cell.AxisZ) (z : Cell.Tag) : ¬ Launch X 0 z := by
  simp [Launch,Graphical.ring]

/-- No launch of the axis lies between the two sides of the cut. -/
lemma cut_quiet {t : ℝ} (h1 : before 0 ≤ before t) (h2 : Shells.after t ≤ Shells.after 0) :
    t = 0 := by
  have a1 := before_iff.mp h1
  rcases Prod.Lex.toLex_le_toLex.mp h2 with h | h
  · exact absurd h a1.not_gt
  · exact h.1

/-- Between the two sides of the cut only the option asks for a step. -/
lemma cut_required {k : Option ℤ} {d : Bool} {z : Option Cell.Tag} (ha : before 0 ≤ a)
    (hb : b ≤ Shells.after 0) : Required X (some (k,d)) j a b z ↔
      (k = some j ∧ a = before 0 ∧ b = between ∧ z = some (j,true)) ∨
      (d = true ∧ a = between ∧ b = Shells.after 0 ∧ z = none) := by
  constructor
  · rintro (⟨t,e,h,rfl,rfl,-⟩ | ⟨s,h,h1,h2,h3⟩ | ⟨s,h,h1,h2,h3⟩)
    · rw [cut_quiet ha hb] at h
      exact absurd h (cut_silent X _)
    · simp only [Option.some.injEq,Prod.mk.injEq] at h
      exact .inl ⟨h.1,h1,h2,h3⟩
    · simp only [Option.some.injEq,Prod.mk.injEq] at h
      exact .inr ⟨h.2,h1,h2,h3⟩
  · rintro (⟨rfl,h1,h2,h3⟩ | ⟨rfl,h1,h2,h3⟩)
    · exact .inr (.inl ⟨d,rfl,h1,h2,h3⟩)
    · exact .inr (.inr ⟨k,rfl,h1,h2,h3⟩)

/-- The history across the cut: the launch step with move m, if any, then the displacement. -/
def crossing (e d : Bool) (i m : ℤ) : History :=
  ⟨before 0,Shells.after 0,i,(if e then [⟨between,some (i,true),m⟩] else []) ++
    (if d then [⟨Shells.after 0,none,-1⟩] else [])⟩

lemma crossing_finish (e d : Bool) (i m : ℤ) : (crossing e d i m).finish =
    i + (if e then m else 0) - (if d then 1 else 0) := by
  cases e <;> cases d <;>
    simp [crossing,History.finish,History.site,History.word,Cell.tracedSites,mid_after.le] <;> ring

lemma crossing_reward (e d : Bool) (i : ℤ) {m : ℤ} (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    (crossing e d i m).reward = if e = true ∧ m = 0 then 1 else 0 := by
  have h := (Cell.cell_data true).2.2
  rcases hm with rfl | rfl | rfl <;> cases e <;> cases d <;>
    simp [crossing,History.reward,Decision.reward] <;>
    rw [h _ (by rw [(Cell.cell_data true).2.1]; simp)] <;> simp

/-- The crossing is a path under its option, for every axis. -/
lemma crossing_across (X : Cell.AxisZ) (k : Option ℤ) (e d : Bool) (i : ℤ) {m : ℤ}
    (hm : m = -1 ∨ m = 0 ∨ m = 1) (he : e = true ↔ k = some i) :
    (crossing e d i m).Across X (some (k,d)) (before 0) (Shells.after 0) := by
  have s0 : (crossing e d i m).site (before 0) = i := by
    cases e <;> cases d <;>
      simp [crossing,History.site,History.word,Cell.tracedSites,zero_mid.not_ge,zero_after.not_ge]
  refine ⟨⟨.inl rfl,.inr (.inl rfl),zero_after.le,?_,?_,?_⟩,rfl,rfl⟩
  · cases e <;> cases d <;> simp [crossing,mid_after]
  · intro q hq
    have hq : (e = true ∧ q = ⟨between,some (i,true),m⟩) ∨
        (d = true ∧ q = ⟨Shells.after 0,none,-1⟩) := by
      rcases List.mem_append.mp hq with h | h
      · split_ifs at h with k
        exacts [.inl ⟨k,List.mem_singleton.mp h⟩,absurd h List.not_mem_nil]
      · split_ifs at h with k
        exacts [.inr ⟨k,List.mem_singleton.mp h⟩,absurd h List.not_mem_nil]
    rcases hq with ⟨h1,rfl⟩ | ⟨h1,rfl⟩
    · refine ⟨?_,mid_after.le,before 0,le_rfl,?_⟩
      · change m ∈ Graphical.readers (Cell.cell true)
        rw [(Cell.cell_data true).2.1]
        rcases hm with rfl | rfl | rfl <;> simp
      · rw [s0]
        exact (cut_required le_rfl mid_after.le).mpr (.inl ⟨he.mp h1,rfl,rfl,rfl⟩)
    · exact ⟨rfl,le_rfl,between,zero_mid.le,
        (cut_required zero_mid.le le_rfl).mpr (.inr ⟨h1,rfl,rfl,rfl⟩)⟩
  · intro a b z ha hb hr
    rcases (cut_required ha hb).mp hr with ⟨h1,rfl,rfl,rfl⟩ | ⟨h1,rfl,rfl,rfl⟩
    · rw [s0] at h1 ⊢
      exact ⟨⟨between,some (i,true),m⟩,by simp [crossing,he.mpr h1],rfl,rfl⟩
    · exact ⟨⟨Shells.after 0,none,-1⟩,by simp [crossing,h1],rfl,rfl⟩

/-- Each step of the price comparison is a path across the cut under one of the six options. -/
lemma step_path (h : Step i y ρ) : ∃ o ∈ sixOptions, ∃ q : History,
    (∀ X, q.Across X o (before 0) (Shells.after 0)) ∧ q.start = i ∧ q.finish = y ∧
      (q.reward:ℝ) = ρ := by
  obtain ⟨x,hy,h⟩ := h
  obtain ⟨d,hd⟩ : ∃ d : Bool, y = x - (if d then 1 else 0) := by
    rcases hy with rfl | rfl
    exacts [⟨false,by simp⟩,⟨true,by simp⟩]
  rcases h with ⟨rfl,rfl⟩ | ⟨l,hl,h⟩
  · refine ⟨some (none,d),⟨none,d,rfl,.inl rfl⟩,crossing false d i 0,
      fun X => crossing_across X none false d i (by simp) (by simp),rfl,?_,?_⟩
    · rw [crossing_finish,hd]; simp
    · rw [crossing_reward _ _ _ (by simp)]; simp
  have hs : some (some l,d) ∈ sixOptions :=
    ⟨some l,d,rfl,by rcases hl with rfl | rfl <;> simp⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,hx,rfl⟩
  · by_cases k : i = l
    · subst k
      refine ⟨_,hs,crossing true d i 0,fun X => crossing_across X _ true d i (by simp) (by simp),
        rfl,?_,?_⟩
      · rw [crossing_finish,hd]; simp
      · rw [crossing_reward _ _ _ (by simp)]; simp
    · refine ⟨_,hs,crossing false d i 0,
        fun X => crossing_across X _ false d i (by simp) (by simp [Ne.symm k]),rfl,?_,?_⟩
      · rw [crossing_finish,hd]; simp
      · rw [crossing_reward _ _ _ (by simp)]; simp [k]
  · refine ⟨_,hs,crossing true d i (x-i),
      fun X => crossing_across X _ true d i (by omega) (by simp),rfl,?_,?_⟩
    · rw [crossing_finish,hd]; simp
    · rw [crossing_reward _ _ _ (by omega)]
      have : ¬ (x - i = 0) := by omega
      simp [this]

/-- An ordinary path has no step across the cut. -/
lemma plain_steps (hp : p.Across X none (before 0) (Shells.after 0)) : p.steps = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro d hd
  obtain ⟨⟨-,-,-,-,h,-⟩,h1,h2⟩ := hp
  obtain ⟨-,h3,a,h4,h5⟩ := h d hd
  rcases h5 with ⟨t,e,h6,rfl,h7,-⟩ | ⟨s,h6,-⟩ | ⟨s,h6,-⟩
  · rw [h7,h2] at h3
    rw [h1] at h4
    rw [cut_quiet h4 h3] at h6
    exact cut_silent X _ h6
  · cases h6
  · cases h6

/-- The ordinary path that rests across the cut. -/
lemma rest_across (X : Cell.AxisZ) (i : ℤ) :
    (⟨before 0,Shells.after 0,i,[]⟩ : History).Across X none (before 0) (Shells.after 0) := by
  refine ⟨⟨.inl rfl,.inr (.inl rfl),zero_after.le,.nil,by simp,?_⟩,rfl,rfl⟩
  rintro a b z ha hb (⟨t,e,h6,rfl,rfl,-⟩ | ⟨s,h6,-⟩ | ⟨s,h6,-⟩)
  · rw [cut_quiet ha hb] at h6
    exact absurd h6 (cut_silent X _)
  · cases h6
  · cases h6

end TetrominoDeposition.Exchange.Windows
