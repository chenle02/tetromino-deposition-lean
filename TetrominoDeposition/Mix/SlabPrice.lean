/-
Le Chen. The slab move at the prices where a crossing can happen. After a crossing the right
value is strictly larger than the left one, so the gain is the lead of the vacancy less the
price gap. Also: a box whose two ends have no sticky launches keeps every search inside. Used
for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.SlabMove

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

open Graphical Cell Competition

variable {p : Race} {h : Profile ℝ} {x r u b : ℝ} {y : ℤ} {I : Set ℤ} {K M : ℕ}
  {w w' v v' : List Launch}

/-- Past the cut the right source is strictly ahead, so a crossing needs a positive gap. -/
theorem crossed_gap (g : Optimal p h x r) (hc : crossed p h x) : x < r := by
  obtain ⟨j,hj,hx⟩ := hc
  have hr : paid p.original.right h j ≤ (r : Value) := g.right.2 ⟨j,rfl⟩
  rcases (g.order.2 j hj).1 with hb|hl
  · rw [paid,hb] at hx
    simp at hx
  · have : (x : Value) < r := by
      rw [← hx]
      refine lt_of_lt_of_le ?_ hr
      exact WithBot.add_lt_add_right (WithBot.coe_ne_bot) hl
    exact WithBot.coe_lt_coe.1 this

/-- The gain of the new word is at least the lead of the vacancy less the old price gap. -/
theorem move_profit (hy : 1 ≤ y) (hu : 0 ≤ u) {k : ℕ} (A B : List Launch) (i : ℤ)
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
    lead (q.cut+1) A - (suffixHeight u W y - u*y + b - suffixHeight u W 0) ≤
      priced (y+1) u b (lineWord (runPair y u b) W') - priced y u b (keepOrdinary W') := by
  intro W W' p q hn hc hM hz
  obtain ⟨e₀,e₁,h₂⟩ := move_gain (b:=b) hy hu A B i hA hB hw hv h₀ h₁ hn hc hM hz
  have hg : suffixHeight u W 0 < suffixHeight u W y - u*y + b :=
    crossed_gap (prefix_optimal hy u b w v i true).step hc
  have hp : priced y u b (keepOrdinary W') ≤
      suffixHeight u W' 0 + (suffixHeight u W y - u*y + b - suffixHeight u W 0) := by
    change max (suffixHeight u W' 0) (suffixHeight u W' y - u*y + b) ≤ _
    refine max_le ?_ ?_ <;> linarith
  linarith

/-- No sticky launch at the sites m and m+1. -/
def Quiet (m : ℤ) (w : List Launch) : Prop :=
  ∀ z ∈ w, z.2 = true → z.1 ≠ some m ∧ z.1 ≠ some (m+1)

/-- Between two quiet pairs every search stays in the box, from every site of the box. -/
theorem quiet_within {m n : ℤ} (hm : Quiet m w) (hn : Quiet n w) {j : ℤ} (h₁ : m < j)
    (h₂ : j ≤ n) : Within (Set.Ioc m n) w j := by
  induction w generalizing j with
  | nil => exact ⟨h₁,h₂⟩
  | cons z w ih =>
    have hm' : Quiet m w := fun a ha => hm a (List.mem_cons_of_mem _ ha)
    have hn' : Quiet n w := fun a ha => hn a (List.mem_cons_of_mem _ ha)
    rcases z with ⟨_|i,_|_⟩
    · exact ih hm' hn' h₁ h₂
    · exact ih hm' hn' h₁ h₂
    · exact ih hm' hn' h₁ h₂
    · refine ⟨ih hm' hn' h₁ h₂,?_⟩
      rintro rfl
      have a₁ : j ≠ m+1 := fun e => (hm _ List.mem_cons_self rfl).2 (congrArg some e)
      have a₂ : j ≠ n := fun e => (hn _ List.mem_cons_self rfl).1 (congrArg some e)
      exact ⟨ih hm' hn' (by omega) (by omega),ih hm' hn' (by omega) (by omega)⟩

end TetrominoDeposition.Mix
