/-
Le Chen. The old event sees the box word only through its shape. The crossing launch lies in
the box, and windows with the same launches outside the box and the same box shape have the
same first crossing, site, heights and box.
-/
module

public import TetrominoDeposition.Mix.BoxWord

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {y i j m c n : ℤ} {u b : ℝ} {K l : ℕ} {U V V' R A B D : List Launch}

/-- **cross_inside.** With l at least 2 the launch of the first crossing lies inside the box. -/
theorem cross_inside (hs : StartCut) (hy : 1 ≤ y) (hl : 2 ≤ l) (hi : (some i,true) ∈ V)
    (hf : FirstAt y u b A i R) (hb : BoxAt V l (crossSite y u b A i) m (m+K)) :
    m+2 ≤ i ∧ i+1 ≤ m+K ∧ (boxCode m K (some i,true)).isSome := by
  have g := prefix_optimal hy u b A R i true
  have h := (hs _ _ _ _ i true g hf.1 hf.2).2
  obtain ⟨⟨h₁,q₁,-⟩,h₂,q₂,-⟩ := hb
  have a₁ := q₁ _ hi rfl
  have a₂ := q₂ _ hi rfl
  simp only [ne_eq,Option.some.injEq] at a₁ a₂
  unfold crossSite at h₁ h₂
  have h₃ : m+2 ≤ i ∧ i+1 ≤ m+K := by omega
  have h₄ : m < i ∧ i ≤ m+K := by omega
  exact ⟨h₃.1,h₃.2,by simp [boxCode,h₄]⟩

lemma swap_perm (h : FreeSwap m K V V') : V.Perm V' := by
  obtain ⟨A,a,b,D,-,rfl,rfl⟩ := h
  exact List.Perm.append_left A (List.Perm.swap b a D)

lemma quiet_perm (h : V.Perm V') : Quiet n V ↔ Quiet n V' :=
  ⟨fun q z hz => q z (h.mem_iff.2 hz),fun q z hz => q z (h.mem_iff.1 hz)⟩

lemma box_perm (h : V.Perm V') : BoxAt V l c m n ↔ BoxAt V' l c m n := by
  simp only [BoxAt,quiet_perm h]

/-- **old_shape.** Two windows with the same launches outside the box and the same box shape: a
rearrangement, the same heights after the letters U, and the same first crossing with its site and
with the same box shape of the letters before it. -/
theorem old_shape (hm : MixSwap) (hc : CrossSwap) (hy : 1 ≤ y) (hu : 0 ≤ u) (q₁ : Quiet m V)
    (q₂ : Quiet (m+K) V) (ho : outerPart m K V = outerPart m K V')
    (hs : shape (boxPart m K V) = shape (boxPart m K V')) (U R : List Launch) :
    V.Perm V' ∧ (∀ j, suffixHeight u (U ++ V' ++ R) j = suffixHeight u (U ++ V ++ R) j) ∧
      ∀ A i, CrossesIn y u b U V R A i → ∃ A', CrossesIn y u b U V' R A' i ∧
        crossSite y u b (U ++ A') i = crossSite y u b (U ++ A) i ∧
        ((boxCode m K (some i,true)).isSome →
          shape (boxPart m K A') = shape (boxPart m K A)) := by
  have h := hm m K V V' ho hs
  clear ho hs
  induction h with
  | refl => exact ⟨List.Perm.refl _,fun _ => rfl,fun A i h => ⟨A,h,rfl,fun _ => rfl⟩⟩
  | @tail B C _ hBC ih =>
    obtain ⟨p,hh,hx⟩ := ih
    obtain ⟨hh',hx'⟩ := hc m K B C hBC ((quiet_perm p).1 q₁) ((quiet_perm p).1 q₂) y u b U R hy hu
    refine ⟨p.trans (swap_perm hBC),fun j => (hh' j).trans (hh j),fun A i h => ?_⟩
    obtain ⟨A₁,h₁,h₂,h₃⟩ := hx A i h
    obtain ⟨A₂,k₁,k₂,k₃⟩ := hx' A₁ i h₁
    exact ⟨A₂,k₁,k₂.trans h₂,fun hi => (k₃ hi).trans (h₃ hi)⟩

end TetrominoDeposition.Mix
