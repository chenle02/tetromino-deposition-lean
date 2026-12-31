/-
Le Chen. The deterministic part of the spatial comparison: nearly straight inputs and nearly
ideal recent scores force two best paths to cross. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LocalCoverTarget
public import TetrominoDeposition.Cell.CompareFlow

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical

namespace SpatialTest

variable {n : Counts} {m : Marks} {s t : Time} {i : ℤ} {f g : Profile ℝ}

/-- A best path from a nearly straight input is nearly best for the line. -/
lemma winner_line (hn : good n) {u μ ε : ℝ} (hf : ∀ y : ℤ, |f y - u*y - μ| ≤ ε) {j y q : ℤ}
    (he : f y + (q:ℝ) = flow realStep n m s f t j) :
    flow realStep n m s (initialLine u) t j - 2*ε ≤ u*y + q := by
  obtain ⟨⟨ds,y₀,q₀⟩,h₀,e₀⟩ := (profile_max (b:=m) (s:=s) (t:=t) (y:=j) hn (initialLine u)).1
  have h₁ := (profile_max (b:=m) (s:=s) (t:=t) (y:=j) hn f).2 (mem_image_of_mem _ h₀)
  change u*(y₀:ℝ) + (q₀:ℝ) = _ at e₀
  change f y₀ + (q₀:ℝ) ≤ _ at h₁
  have a := abs_le.1 (hf y₀)
  have b := abs_le.1 (hf y)
  linarith

lemma line_le (hn : good n) (u : ℝ) {j y q : ℤ} {cs : List ℤ}
    (hp : (cs,y,q) ∈ routes n m s t j) :
    u*y + q ≤ flow realStep n m s (initialLine u) t j :=
  (profile_max (b:=m) (s:=s) (t:=t) (y:=j) hn (initialLine u)).2 (mem_image_of_mem _ hp)

/-- The inputs f, g are within ε of lines of slopes w < z. The three straight
scores at the two outputs are within ε of S times the speeds. If the secants
of the speed are separated, the increments are ordered. -/
theorem ordered_runs (hn : good n) (hst : s ≤ t) {w β z μ ν ε S vw vβ vz : ℝ} (h₁ : w < β) (h₂ : β < z)
    (hf : ∀ y : ℤ, |f y - w*y - μ| ≤ ε) (hg : ∀ y : ℤ, |g y - z*y - ν| ≤ ε)
    (sw : |flow realStep n m s (initialLine w) t (i+1) - w*((i+1:ℤ):ℝ) - S*vw| ≤ ε)
    (sβ₁ : |flow realStep n m s (initialLine β) t (i+1) - β*((i+1:ℤ):ℝ) - S*vβ| ≤ ε)
    (sβ₀ : |flow realStep n m s (initialLine β) t i - β*(i:ℝ) - S*vβ| ≤ ε)
    (sz : |flow realStep n m s (initialLine z) t i - z*(i:ℝ) - S*vz| ≤ ε)
    (gap : S*((vβ-vw)/(β-w)) + 4*ε/(β-w) + 1 ≤ S*((vz-vβ)/(z-β)) - 4*ε/(z-β)) :
    flow realStep n m s f t (i+1) - flow realStep n m s f t i ≤
      flow realStep n m s g t (i+1) - flow realStep n m s g t i := by
  obtain ⟨⟨ys,y,p⟩,hy,ey⟩ := (profile_max (b:=m) (s:=s) (t:=t) (y:=i+1) hn f).1
  obtain ⟨⟨xs,x,q⟩,hx,ex⟩ := (profile_max (b:=m) (s:=s) (t:=t) (y:=i) hn g).1
  change f y + (p:ℝ) = _ at ey
  change g x + (q:ℝ) = _ at ex
  have a₁ := winner_line hn hf ey
  have a₂ := line_le hn β hy
  have b₁ := winner_line hn hg ex
  have b₂ := line_le hn β hx
  have c₁ := abs_le.1 sw
  have c₂ := abs_le.1 sβ₁
  have c₃ := abs_le.1 sβ₀
  have c₄ := abs_le.1 sz
  push_cast at c₁ c₂ a₁ a₂
  have pw : 0 < β-w := sub_pos.2 h₁
  have pz : 0 < z-β := sub_pos.2 h₂
  have up : (y:ℝ) - (i+1) ≤ S*((vβ-vw)/(β-w)) + 4*ε/(β-w) := by
    rw [mul_div_assoc', ← add_div, le_div_iff₀ pw]
    nlinarith
  have lo : S*((vz-vβ)/(z-β)) - 4*ε/(z-β) ≤ (x:ℝ) - i := by
    rw [mul_div_assoc', ← sub_div, div_le_iff₀ pz]
    nlinarith
  have hyx : y ≤ x := by
    have : (y:ℝ) ≤ x := by linarith
    exact_mod_cast this
  -- the winner to i starts to the right of the winner to i+1
  obtain ⟨xl,yr,a,b,ha,hb,he⟩ :=
    Exchange.exchangeStarts n m hn.1 s t hst i (i+1) (by omega) xs ys x y q p hx hy hyx
  have hl : f y + a ≤ _ :=
    (profile_max (b:=m) (s:=s) (t:=t) (y:=i) hn f).2 ⟨(xl,y,a),ha,rfl⟩
  have hr : g x + b ≤ _ :=
    (profile_max (b:=m) (s:=s) (t:=t) (y:=i+1) hn g).2 ⟨(yr,x,b),hb,rfl⟩
  have eq : (a:ℝ) + b = q + (p:ℝ) := by exact_mod_cast he
  linarith

end SpatialTest

end TetrominoDeposition.Cell
