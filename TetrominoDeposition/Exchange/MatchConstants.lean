/-
Le Chen. The two triples of test 1 and the duration d of the short pieces, in the order
K₀, A₀, L₀, K₁, η₁, δ₁, η₀, δ₀, d. There is no circle, as L₀ does not depend on η₀. And the
short joins between two strips on the same side. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchTarget
public import TetrominoDeposition.Exchange.MatchJoin

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

/-- The polynomial bound of test 1 at the site radius K and the cost A. -/
def Bounds.bound (E : Bounds) (K A : ℝ) : ℝ := E.C * (1+K+A)^E.k

lemma Bounds.one_le (E : Bounds) {K A : ℝ} (hK : 1 ≤ K) (hA : 1 ≤ A) : 1 ≤ E.bound K A :=
  one_le_mul_of_one_le_of_one_le E.one (one_le_pow₀ (by linarith))

/-- The choice of the constants. Here K is any site radius that K₁ must exceed, ε the
allowance for the costs, and ω that for the sites at the windows. -/
theorem choose_constants (E : Bounds) {K₀ A₀ A₁ K ε ω : ℝ} (hK₀ : 1 ≤ K₀) (hA₀ : 1 ≤ A₀)
    (hA₁ : 1 ≤ A₁) (hε : 0 < ε) (hω : 0 < ω) :
    ∃ K₁ η₁ η₀ d : ℝ, 1 ≤ K₁ ∧ K ≤ K₁ ∧ E.bound K₀ A₀ ≤ K₁ ∧ 0 < η₁ ∧ 7*η₁ ≤ ε ∧ 0 < η₀ ∧
      η₀ ≤ ε ∧ η₀ + η₁ ≤ ω ∧ 0 < d ∧ d ≤ 1/4 ∧ d ≤ E.δ K₀ A₀ η₀ ∧ d ≤ E.δ K₁ A₁ η₁ ∧
      d + η₀ ≤ E.δ K₁ A₁ η₁ := by
  have k1 : 1 ≤ max K (E.bound K₀ A₀) := (E.one_le hK₀ hA₀).trans (le_max_right _ _)
  set K₁ := max K (E.bound K₀ A₀) with hK₁
  have e1 : 0 < min (ε/7) (ω/2) := lt_min (by linarith) (by linarith)
  set η₁ := min (ε/7) (ω/2) with hη₁
  have d1 := E.pos K₁ A₁ η₁ k1 hA₁ e1
  have e0 : 0 < min (min ε (ω/2)) (E.δ K₁ A₁ η₁/2) :=
    lt_min (lt_min hε (by linarith)) (by linarith)
  set η₀ := min (min ε (ω/2)) (E.δ K₁ A₁ η₁/2) with hη₀
  have d0 := E.pos K₀ A₀ η₀ hK₀ hA₀ e0
  have a1 : η₁ ≤ ε/7 := min_le_left _ _
  have a2 : η₁ ≤ ω/2 := min_le_right _ _
  have a3 : η₀ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have a4 : η₀ ≤ ω/2 := (min_le_left _ _).trans (min_le_right _ _)
  have a5 : η₀ ≤ E.δ K₁ A₁ η₁/2 := min_le_right _ _
  have b1 : min (1/4) (min (E.δ K₀ A₀ η₀) (E.δ K₁ A₁ η₁/2)) ≤ E.δ K₁ A₁ η₁/2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨K₁,η₁,η₀,min (1/4) (min (E.δ K₀ A₀ η₀) (E.δ K₁ A₁ η₁/2)),k1,le_max_left _ _,
    le_max_right _ _,e1,by linarith,e0,a3,by linarith,
    lt_min (by norm_num) (lt_min d0 (by linarith)),min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),by linarith,by linarith⟩

/-- A short piece of p between two strips, where the changed clocks Y agree with X. It costs
at least -ηB, and it moves at most ηW if its cost is at most A B. -/
theorem short_join {X Y : AxisZ} {o : ZeroOption} {p : History} (hY : Cutting Y)
    (hp : p.Valid Y o) {c d v ρ W B K A L δ η : ℝ} (h1 : p.On o (after c))
    (h0 : p.On o (before d)) (hcd : c < d) (hs : SeesSame Y X p (after c) (before d))
    (hT : BoundedPaths X o v ρ W B 8 K A L δ η) (n₁ : |c| ≤ 8*ρ) (n₂ : |d| ≤ 8*ρ)
    (hK : |(p.site (after c):ℝ)| ≤ K*W) (hδ : d - c ≤ δ*ρ) :
    -(η*B) ≤ (p.restrict (after c) (before d)).cost v ∧
      ((p.restrict (after c) (before d)).cost v ≤ A*B →
        |(p.site (before d):ℝ) - p.site (after c)| ≤ η*W) := by
  have hab : after c ≤ before d := PassageAgreement.after_le_before.mpr hcd
  have hq := portion_any hY hp h1 h0 hab hs
  have h := hT _ hq.1.1 n₁ n₂ (.inl (by rw [hq.2.1]; exact hK))
  refine ⟨h.2.1 hδ,fun hc => ?_⟩
  have h2 := ((h.2.2 hc).2 _ _ (on_first hq.1.1) (on_last hq.1.1) hab n₁ n₂).2 hδ
  change |((p.restrict (after c) (before d)).site (before d):ℝ) -
    (p.restrict (after c) (before d)).site (after c)| ≤ η*W at h2
  rwa [cut_site hY hp h1 h0 ⟨hab,le_rfl⟩,cut_site hY hp h1 h0 ⟨le_rfl,hab⟩] at h2

end TetrominoDeposition.Exchange.Match
