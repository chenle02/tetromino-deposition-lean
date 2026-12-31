/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchCatch.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Meet
public import TetrominoDeposition.Sh.UprightMatch.Rebuild

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Shells Shells.Variables Exchange.System

variable {s : System} {i J : Bool} {u π : History}

/-- The reconstruction u is in the class J of the path and has slack below ξ'. The first
bound is that of `reconstruct`, the second one the slack of the path in the changed system. -/
theorem reconstructed_tame {c V M y ξ ξ' ζ B T K : ℝ} (hB : 0 < B) (hy : 0 ≤ y)
    (hr : s.Runs none i u c) (he : (Windows.best s i) - (c + (pay u)) = y*B)
    (h : (y + (if i = J then 0 else ξ) - ζ)*B ≤ V - M) (hV : V - M ≤ ζ*B)
    (hξ : ξ' ≤ ξ) (hζ : 2*ζ < ξ')
    (hK : ∀ a, u.On none a → |time a| ≤ T → |(u.site a:ℝ)| ≤ K) :
    i = J ∧ Tame s J (ξ'*B) T K u ∧ Tame s J (ξ*B) T K u := by
  obtain ⟨rfl,h1⟩ := right_class hB hy h hV hξ hζ
  have h2 := mul_le_mul_of_nonneg_right h1.le hB.le
  have h3 := mul_le_mul_of_nonneg_right hξ hB.le
  exact ⟨rfl,⟨c,hr,by linarith,hK⟩,⟨c,hr,by linarith,hK⟩⟩

lemma tame_on {e T K : ℝ} (hs : (Able s)) (hu : Tame s J e T K u) :
    u.On none (before 0) := by
  obtain ⟨c,⟨⟨-,f,l⟩,-⟩,-⟩ := hu
  exact ⟨before_layer _ _,by rw [f]; exact Exchange.Windows.before_iff.mpr (by linarith [hs.time.1]),
    by rw [l]; exact Exchange.Windows.before_iff.mpr (sub_pos.mpr hs.time.2).le⟩

/-- A site within f W of the reconstruction at the cut lies in the window. Here z bounds the
witness at the cut, in units W. -/
theorem in_window {ρ W B D₀ ξ ξ' w f z : ℝ} {x : ℤ} (hs : (Able s)) (hW : 0 ≤ W)
    (hm : MeetsMany s ρ W B D₀ ξ ξ' w) (hu : Tame s J (ξ'*B) (8*ρ) (D₀*W) u)
    (hπ : Tame s J (ξ'*B) (8*ρ) (D₀*W) π) (hz : |(π.site (before 0):ℝ)| ≤ z*W)
    (hx : |(x:ℝ) - u.site (before 0)| ≤ f*W) (hw : f + w/10 + z ≤ w) :
    x ∈ siteWindow 0 (w*W) := by
  have h1 := (hm J u π).2 hu hπ (before 0) (tame_on hs hu) (tame_on hs hπ) rfl
  have h2 := mul_le_mul_of_nonneg_right hw hW
  change |(x:ℝ) - 0| ≤ w*W
  rw [abs_le] at *
  constructor <;> nlinarith

end TetrominoDeposition.Sh.Upright.MatchPort
