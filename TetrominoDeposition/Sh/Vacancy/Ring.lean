/- Le Chen. X1a. Prefix and suffix on both faces of one inserted ring. -/
module

public import TetrominoDeposition.Sh.Vacancy.Step

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

open CuttingPlanarity
variable {n m : Counts} {a c d : Layer} {A B : Sources} {T t : Time} {i j : ℤ}

lemma silent_arrival (hn : good n) (ht : t ≤ T) (hf : ∀ i, ¬ring n i t) (A : Sources) :
    arrival n A (pre T) (post t) = arrival n A (pre T) (pre t) := by
  funext y
  apply eq_of_forall_ge_iff
  intro v
  rw [arrival_step hn ht]
  simp [edge,hf]

lemma silent_cont (hn : good n) (hf : ∀ i, ¬ring n i t) :
    Anchor.continuation n (pre t) (post 0) = Anchor.continuation n (post t) (post 0) := by
  funext x
  apply eq_of_forall_ge_iff
  intro v
  rw [cont_step hn]
  simp [edge,hf]

lemma ring_arrival (hm : good m) (ht : t ≤ T) (he : ∀ i, ring m i t ↔ i = j) (A : Sources) :
    arrival m A (pre T) (post t) = launch j (arrival m A (pre T) (pre t)) := by
  funext y
  apply eq_of_forall_ge_iff
  intro v
  rw [arrival_step hm ht]
  let F := arrival m A (pre T) (pre t)
  change (∀ x q, edge m t x y q → F x + ↑q ≤ v) ↔ launch j F y ≤ v
  constructor
  · intro h
    have stay (hy : y ≠ j) : F y ≤ v := by
      simpa using h y 0 (by simp [edge,he,hy])
    have move (hy : |y-j| ≤ 1) : F j + ↑(1:ℝ) ≤ v :=
      h j 1 (by simp [edge,he,hy])
    unfold launch
    split_ifs with hy hy'
    · exact move (by rw [abs_le];omega)
    · exact max_le (stay hy) (move (by rw [abs_le];omega))
    exact stay hy
  intro h x q hx
  unfold edge at hx
  rw [he] at hx
  split at hx
  next e =>
    subst x
    obtain ⟨hy,rfl⟩ := hx
    rw [abs_le] at hy
    unfold launch at h
    split_ifs at h
    · exact h
    · exact (le_max_right _ _).trans h
    omega
  next e =>
    obtain ⟨rfl,rfl⟩ := hx
    unfold launch at h
    rw [ite_eq_right e] at h
    simp only [WithBot.coe_zero,add_zero]
    split at h
    · exact (le_max_left _ _).trans h
    exact h

lemma ring_cont (hm : good m) (he : ∀ i, ring m i t ↔ i = j) :
    Anchor.continuation m (pre t) (post 0) =
      backward j (Anchor.continuation m (post t) (post 0)) := by
  funext x
  apply eq_of_forall_ge_iff
  intro v
  rw [cont_step hm]
  by_cases hx : x = j
  · subst x
    rw [backward,ite_eq_left rfl,max_le_iff,max_le_iff]
    constructor
    · intro h
      exact ⟨h j 1 (by simp [edge,he]),h (j-1) 1 (by simp [edge,he]),
        h (j+1) 1 (by simp [edge,he])⟩
    rintro ⟨h₁,h₂,h₃⟩ y q h
    simp only [edge,he] at h
    obtain ⟨hy,rfl⟩ := h
    rw [abs_le] at hy
    rcases (show y = j ∨ y = j-1 ∨ y = j+1 by omega) with rfl|rfl|rfl
    · exact h₁
    · exact h₂
    · exact h₃
  simp [backward,edge,he,hx]

lemma transfer_iff (hn : good n) (hm : good m) (hs : Span a c)
    (e : ∀ i u, a ≤ pre u → post u ≤ c → (ring m i u ↔ ring n i u)) (p : History) :
    path m a c p ↔ path n a c p :=
  ⟨fun hp => transfer hm.1 hn.1 hs hp (fun _ => e _ _),
   fun hp => transfer hn.1 hm.1 hs hp (fun _ h k => (e _ _ h k).symm)⟩

theorem oneRing : OneRing := by
  intro n m hn hm T t ht j hf hi A B D
  have he (i : ℤ) : ring m i t ↔ i = j := by simp [hi,hf]
  have hlt : ¬post t ≤ pre t := (pre_lt_post _).not_ge
  have ha (U : Sources) : arrival m U (pre T) (pre t) = arrival n U (pre T) (pre t) := by
    have eq := transfer_iff hn hm (span_pre ht) (by
      intro i u _ hu
      have ne : u ≠ t := fun e => hlt (e ▸ hu)
      simp [hi,ne])
    funext x
    simp only [Anchor.arrival,eq]
  have hc : Anchor.continuation m (post t) (post 0) = Anchor.continuation n (pre t) (post 0) := by
    have hs : Span (post t) (post 0) := ⟨post_layer _ _,post_layer _ _,post_zero _,le_rfl⟩
    have eq := transfer_iff hn hm hs (by
      intro i u hu _
      have ne : u ≠ t := fun e => hlt (e ▸ hu)
      simp [hi,ne])
    rw [silent_cont hn hf]
    funext x
    simp only [Anchor.continuation,eq]
  simp only [D,rows,update,silent_arrival hn ht hf,ring_arrival hm ht he,ring_cont hm he,
    ha,hc,silent_cont hn hf,and_self]

end TetrominoDeposition.Sh.Vacancy
