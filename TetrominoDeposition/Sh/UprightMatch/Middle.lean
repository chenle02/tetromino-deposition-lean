/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchMiddle.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Trade

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables

variable {X Y : AxisZ} {o : ZeroOption} {p : History} {a b : Layer} {v ρ W B T K A L δ η : ℝ}

/-- A short piece of a path costs at least -η B. -/
lemma short_low (hc : Cutting X) (hb : Swaps.BoundedPaths X o v ρ W B T K A L δ η)
    (hp : p.Valid X o) (ha : p.On o a) (hb' : p.On o b) (hab : a ≤ b)
    (ta : nearTime (T*ρ) a) (tb : nearTime (T*ρ) b)
    (hs : nearSite (K*W) (p.site a) ∨ nearSite (K*W) (p.site b)) (hd : time b - time a ≤ δ*ρ) :
    -(η*B) ≤ (cost v (p.restrict a b)) := by
  have h := cut_endpoints hc hp ha hb' hab
  refine (hb _ h.1.1 ta tb ?_).2.1 hd
  rwa [h.2.1,h.2.2]

/-- A portion of a path that avoids the option is an ordinary path of the other field. -/
lemma portion_none (hc : Cutting X) (hp : p.Valid X o) (ha : p.On o a) (hb : p.On o b)
    (hab : a ≤ b) (ho : (p.restrict a b).Across X none a b) (h : SeesSame X Y p a b) :
    Endpoints Y none a b (p.site a) (p.site b) (p.restrict a b) := by
  have he := cut_endpoints hc hp ha hb hab
  refine persist_ends ⟨ho,he.2⟩ fun t h1 h2 e => ?_
  have h3 : before t ≤ b := (Diameter.splice_before_lt_after t).le.trans h2
  rw [cut_site hc hp ha hb ⟨h1,h3⟩]
  exact h t h1 h2 e

/-- The new middle. The layers b₀ to b₆ are at -1/2, -7/16, -h, h, 1/8, 7/16 and 1/2. The
pieces r₁, r₂ and r₃ correct the ends, and w returns to its site across the hole. The new
path follows p on [b₁,b₂] and on [b₄,b₅] and costs at most 7 η B more than p. -/
theorem new_middle (hX : Cutting X) (hY : Cutting Y) (hp : p.Valid X o)
    {b₀ b₁ b₂ b₃ b₄ b₅ b₆ : Layer} {i j : ℤ} {r₁ r₂ r₃ w : History}
    (o₀ : p.On o b₀) (o₁ : p.On o b₁) (o₂ : p.On o b₂) (o₃ : p.On o b₃) (o₄ : p.On o b₄)
    (o₅ : p.On o b₅) (o₆ : p.On o b₆) (h01 : b₀ ≤ b₁) (h12 : b₁ ≤ b₂) (h23 : b₂ ≤ b₃)
    (h34 : b₃ ≤ b₄) (h45 : b₄ ≤ b₅) (h56 : b₅ ≤ b₆)
    (n₁ : (p.restrict b₁ b₂).Across X none b₁ b₂) (n₂ : (p.restrict b₄ b₅).Across X none b₄ b₅)
    (s₁ : SeesSame X Y p b₁ b₂) (s₂ : SeesSame X Y p b₄ b₅)
    (e₁ : Endpoints Y none b₀ b₁ i (p.site b₁) r₁)
    (ew : Endpoints Y none b₂ b₃ (p.site b₂) (p.site b₂) w)
    (e₂ : Endpoints Y none b₃ b₄ (p.site b₂) (p.site b₄) r₂)
    (e₃ : Endpoints Y none b₅ b₆ (p.site b₅) j r₃)
    (c₁ : (cost v r₁) ≤ (cost v (p.restrict b₀ b₁)) + η*B) (cw : (cost v w) ≤ η*B)
    (cd : -(η*B) ≤ (cost v (p.restrict b₂ b₃)))
    (c₂ : (cost v r₂) ≤ (cost v (p.restrict b₃ b₄)) + η*B)
    (c₃ : (cost v r₃) ≤ (cost v (p.restrict b₅ b₆)) + η*B)
    (cf : -(η*B) ≤ (cost v (p.restrict p.first b₀)))
    (cl : -(η*B) ≤ (cost v (p.restrict b₆ p.last))) :
    ∃ t, Endpoints Y none b₀ b₆ i j t ∧ (∀ d ∈ Icc b₁ b₂, t.site d = p.site d) ∧
      (∀ d ∈ Icc b₄ b₅, t.site d = p.site d) ∧ (∀ d ∈ Icc b₂ b₃, t.site d = w.site d) ∧
      (cost v t) ≤ (cost v p) + 7*(η*B) := by
  have m₁ := portion_none hX hp o₁ o₂ h12 n₁ s₁
  have m₂ := portion_none hX hp o₄ o₅ h45 n₂ s₂
  obtain ⟨g5,k5⟩ := glue hY m₂ e₃ v
  obtain ⟨g4,k4⟩ := glue hY e₂ g5 v
  obtain ⟨g3,k3⟩ := glue hY ew g4 v
  obtain ⟨g2,k2⟩ := glue hY m₁ g3 v
  obtain ⟨g1,k1⟩ := glue hY e₁ g2 v
  have h26 := h23.trans (h34.trans (h45.trans h56))
  refine ⟨_,g1,fun d hd => ?_,fun d hd => ?_,fun d hd => ?_,?_⟩
  · rw [(join_sites hY e₁ g2).2 d ⟨hd.1,hd.2.trans h26⟩,(join_sites hY m₁ g3).1 d hd]
    exact cut_site hX hp o₁ o₂ hd
  · have h4 : b₄ ≤ d := hd.1
    have h6 : d ≤ b₆ := hd.2.trans h56
    have h3 := h34.trans h4
    have h2 := h23.trans h3
    rw [(join_sites hY e₁ g2).2 d ⟨h12.trans h2,h6⟩,(join_sites hY m₁ g3).2 d ⟨h2,h6⟩,
      (join_sites hY ew g4).2 d ⟨h3,h6⟩,(join_sites hY e₂ g5).2 d ⟨h4,h6⟩,
      (join_sites hY m₂ e₃).1 d hd]
    exact cut_site hX hp o₄ o₅ hd
  · have h2 : b₂ ≤ d := hd.1
    have h6 : d ≤ b₆ := hd.2.trans (h34.trans (h45.trans h56))
    rw [(join_sites hY e₁ g2).2 d ⟨h12.trans h2,h6⟩,(join_sites hY m₁ g3).2 d ⟨h2,h6⟩,
      (join_sites hY ew g4).1 d hd]
  · have l6 := cost_split hX hp o₆ v
    have hf := on_first hp
    have l5 := cut_cost hX hp hf o₅ o₆ o₅.2.1 h56 v
    have l4 := cut_cost hX hp hf o₄ o₅ o₄.2.1 h45 v
    have l3 := cut_cost hX hp hf o₃ o₄ o₃.2.1 h34 v
    have l2 := cut_cost hX hp hf o₂ o₃ o₂.2.1 h23 v
    have l1 := cut_cost hX hp hf o₁ o₂ o₁.2.1 h12 v
    have l0 := cut_cost hX hp hf o₀ o₁ o₀.2.1 h01 v
    linarith

/-- The cost of a path is the sum of its nine parts at eight layers. -/
theorem nine_parts (hc : Cutting X) (hp : p.Valid X o) {l : Fin 8 → Layer}
    (ho : ∀ i, p.On o (l i)) (hl : Monotone l) (v : ℝ) :
    (cost v p) = (cost v (p.restrict p.first (l 0))) + (cost v (p.restrict (l 0) (l 1))) +
      (cost v (p.restrict (l 1) (l 2))) + (cost v (p.restrict (l 2) (l 3))) +
      (cost v (p.restrict (l 3) (l 4))) + (cost v (p.restrict (l 4) (l 5))) +
      (cost v (p.restrict (l 5) (l 6))) + (cost v (p.restrict (l 6) (l 7))) +
      (cost v (p.restrict (l 7) p.last)) := by
  have hf := on_first hp
  have h (i j : Fin 8) (hij : i ≤ j) := cut_cost hc hp hf (ho i) (ho j) (ho i).2.1 (hl hij) v
  have h1 := h 0 1 (by decide)
  have h2 := h 1 2 (by decide)
  have h3 := h 2 3 (by decide)
  have h4 := h 3 4 (by decide)
  have h5 := h 4 5 (by decide)
  have h6 := h 5 6 (by decide)
  have h7 := h 6 7 (by decide)
  have h8 := cost_split hc hp (ho 7) v
  linarith

end TetrominoDeposition.Sh.Upright.MatchPort
