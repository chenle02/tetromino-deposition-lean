/-
Le Chen. A slab of stays inserted at the first crossing. If the site of the path has the
largest count of the slab, the first crossing keeps its place, both prices stay in order and
the vacancy gains its lead. Used for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.Thinning

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {p q : Race} {h f g : Profile ℝ} {i j y : ℤ} {e : Bool} {x r u b c : ℝ} {K M : ℕ}
  {v v' w w' A B : List Launch} {I : Set ℤ}

lemma row_raise (hf : ∀ j, f j ≤ g j + c) (z : Letter) (j : ℤ) :
    readRow z f j ≤ readRow z g j + c := by
  unfold readRow
  split_ifs
  · rw [← max_add_add_right,← max_add_add_right]
    exact max_le_max (by linarith [hf j]) (max_le_max (hf _) (hf _))
  · linarith [hf j]
  · exact hf j

lemma height_raise (w : List Launch) (hf : ∀ j, suffixHeight u v j ≤ suffixHeight u v' j + c)
    (j : ℤ) : suffixHeight u (w ++ v) j ≤ suffixHeight u (w ++ v') j + c := by
  induction w generalizing j with
  | nil => exact hf j
  | cons a w ih =>
    rcases a with ⟨_|i,e⟩
    · exact ih j
    · exact row_raise ih (i,e) j

/-- The slab with the sticky launch at the vacancy after its part A. -/
def slab (A B v : List Launch) : List Launch := A ++ (none,true) :: (B ++ v)

lemma height_slab (hA : ∀ a ∈ A, a.2 = false) (hB : ∀ a ∈ B, a.2 = false) (j : ℤ) :
    suffixHeight u (slab A B v) j = suffixHeight u v j + (visits j A + visits j B : ℕ) := by
  unfold slab
  rw [height_run hA]
  change suffixHeight u (B ++ v) j + _ = _
  rw [height_run hB]
  push_cast
  ring

lemma crossed_slab (g : Optimal p (readRow (i,e) (suffixHeight u v)) x r)
    (g' : Optimal p (readRow (i,e) (suffixHeight u (slab A B v))) c b)
    (hA : ∀ a ∈ A, a.2 = false) (hB : ∀ a ∈ B, a.2 = false)
    (hn : ¬ crossed p (readRow (i,e) (suffixHeight u v)) x)
    (hc : crossed (send p (some i,e)) (suffixHeight u v) x)
    (hM : ∀ j, visits j A + visits j B ≤ M)
    (hz : visits ((send p (some i,e)).cut+1) A + visits ((send p (some i,e)).cut+1) B = M) :
    c = x + M ∧ ¬ crossed p (readRow (i,e) (suffixHeight u (slab A B v))) c ∧
      crossed (send p (some i,e)) (suffixHeight u (slab A B v)) c := by
  have hw := first_crossing g hn hc
  have up (j : ℤ) : suffixHeight u (slab A B v) j ≤ suffixHeight u v j + M := by
    rw [height_slab hA hB]
    gcongr
    exact_mod_cast hM j
  have hwin : paid (send p (some i,e)).original.left (suffixHeight u (slab A B v))
      ((send p (some i,e)).cut+1) = ((x+M : ℝ) : Value) := by
    rw [paid,height_slab hA hB,hz,WithBot.coe_add,← add_assoc]
    change paid _ _ _ + _ = _
    rw [hw.win]
    rfl
  have top (Z : Board) (F G : Profile ℝ) (hF : ∀ j, F j ≤ G j + M) (j : ℤ) :
      paid Z F j ≤ paid Z G j + ((M:ℝ) : Value) := by
    rw [paid,paid,add_assoc]
    exact add_le_add le_rfl (WithBot.coe_le_coe.2 (hF j))
  have hcx : c = x + M := by
    apply le_antisymm
    · obtain ⟨j,hj⟩ := g'.step.left.1
      have h₁ := (top _ _ _ up j).trans (add_le_add (g.step.left.2 ⟨j,rfl⟩) le_rfl)
      exact WithBot.coe_le_coe.1 (hj.symm.trans_le h₁)
    · exact WithBot.coe_le_coe.1 (hwin.symm.trans_le (g'.step.left.2 ⟨_,rfl⟩))
  refine ⟨hcx,?_,⟨_,lt_add_one _,hwin.trans (by rw [hcx])⟩⟩
  rintro ⟨j,hj,hx⟩
  refine hn ⟨j,hj,le_antisymm (g.left.2 ⟨j,rfl⟩) ?_⟩
  have h₁ := hx.symm.trans_le (top _ _ _ (row_raise up (i,e)) j)
  rw [hcx,WithBot.coe_add] at h₁
  exact (WithBot.add_le_add_iff_right (by simp)).1 h₁

/-- The slab move at the first crossing. The left value rises by exactly the largest count,
the right value by at most that, and the enlarged search earns the lead of the vacancy. -/
theorem slab_gain (hy : 1 ≤ y) (hu : 0 ≤ u) (w A B v : List Launch) (i : ℤ) (e : Bool)
    (hA : ∀ a ∈ A, a.2 = false) (hB : ∀ a ∈ B, a.2 = false) :
    let W := w ++ (some i,e) :: v
    let W' := w ++ (some i,e) :: slab A B v
    let p := w.foldl send (runPair y u b)
    let q := send p (some i,e)
    ¬ crossed p (readRow (i,e) (suffixHeight u v)) (suffixHeight u W 0) →
    crossed q (suffixHeight u v) (suffixHeight u W 0) →
    (∀ j, visits j A + visits j B ≤ M) →
    visits (q.cut+1) A + visits (q.cut+1) B = M →
    suffixHeight u W' 0 = suffixHeight u W 0 + M ∧
      suffixHeight u W' y ≤ suffixHeight u W y + M ∧
      suffixHeight u W' 0 + lead (q.cut+1) A ≤
        priced (y+1) u b (lineWord (runPair y u b) W') := by
  intro W W' p q hn hc hM hz
  obtain ⟨h₁,h₂,h₃⟩ := crossed_slab (prefix_optimal hy u b w v i e)
    (prefix_optimal hy u b w (slab A B v) i e) hA hB hn hc hM hz
  refine ⟨h₁,?_,wide_gain hy hu w A (B ++ v) i e hA h₂ h₃⟩
  have up (l : ℤ) : suffixHeight u (slab A B v) l ≤ suffixHeight u v l + M := by
    rw [height_slab hA hB]
    gcongr
    exact_mod_cast hM l
  exact height_raise w (fun j => row_raise up (i,e) j) y

/-- Deletion of layers and the slab together. The left value of the new word is the old one less
the deleted layers plus the largest count of the slab. -/
theorem move_gain (hy : 1 ≤ y) (hu : 0 ≤ u) {k : ℕ} (A B : List Launch) (i : ℤ)
    (hA : ∀ a ∈ A, a.2 = false) (hB : ∀ a ∈ B, a.2 = false)
    (hw : Thin I k w w') (hv : Thin I K v v')
    (h₀ : Within I (w ++ (some i,true) :: v) 0) (h₁ : Within I (w ++ (some i,true) :: v) y) :
    let W := w ++ (some i,true) :: v
    let W' := w' ++ (some i,true) :: slab A B v'
    let p := w.foldl send (runPair y u b)
    let q := send p (some i,true)
    ¬ crossed p (readRow (i,true) (suffixHeight u v)) (suffixHeight u W 0) →
    crossed q (suffixHeight u v) (suffixHeight u W 0) →
    (∀ j, visits j A + visits j B ≤ M) →
    visits (q.cut+1) A + visits (q.cut+1) B = M →
    suffixHeight u W' 0 = suffixHeight u W 0 - (k+K:ℕ) + M ∧
      suffixHeight u W' y ≤ suffixHeight u W y - (k+K:ℕ) + M ∧
      suffixHeight u W' 0 + lead (q.cut+1) A ≤
        priced (y+1) u b (lineWord (runPair y u b) W') := by
  intro W W' p q hn hc hM hz
  have hs := hv.sticky (some i)
  have ht := hw.append hs
  have e₀ := thin_height (u:=u) ht h₀
  have e₁ := thin_height (u:=u) ht h₁
  have hl : Level 0 (runPair y u b) (runPair y u b) :=
    ⟨rfl,fun j => by simp,fun j => by simp⟩
  have hr : ∀ j, occupied (runPair y u b) j → Within I (w ++ (some i,true) :: v) j := by
    intro j hj
    by_cases hj₀ : j = 0
    · exact hj₀ ▸ h₀
    by_cases hj₁ : j = y
    · exact hj₁ ▸ h₁
    · simp [occupied,runPair,beginRace,start,hj₀,hj₁] at hj
  obtain ⟨l₁,r₁⟩ := thin_race hw hl hr
  obtain ⟨l₂,r₂⟩ := thin_race (v:=v) (Thin.nil.sticky (I:=I) (some i)) l₁ r₁
  have c₁ := (thin_crossed l₁ hs r₁ (u:=u) (suffixHeight u W 0)).not.1 hn
  have c₂ := (thin_crossed l₂ hv r₂ (u:=u) (suffixHeight u W 0)).1 hc
  have cut : (send (w'.foldl send (runPair y u b)) (some i,true)).cut = q.cut := l₂.cut.symm
  have ex : suffixHeight u W 0 - (0+k:ℕ) - K =
      suffixHeight u (w' ++ (some i,true) :: v') 0 := by
    rw [e₀]
    push_cast
    ring
  have ex' : suffixHeight u W 0 - (0+k+0:ℕ) - K =
      suffixHeight u (w' ++ (some i,true) :: v') 0 := by
    rw [e₀]
    push_cast
    ring
  rw [ex] at c₁
  rw [ex'] at c₂
  have hg := slab_gain (b:=b) hy hu w' A B v' i true hA hB c₁ c₂ hM (by rw [cut]; exact hz)
  rw [cut] at hg
  refine ⟨hg.1.trans ?_,hg.2.1.trans (le_of_eq ?_),hg.2.2⟩
  · rw [e₀]
    ring
  · rw [e₁]
    ring

end TetrominoDeposition.Mix
