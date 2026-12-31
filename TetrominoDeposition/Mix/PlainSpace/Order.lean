/-
Le Chen. Plain spatial bound: the order of the gradients at two ages.
Book, Chapter 19, L:mix-cover, as in L:fixed-age-order. Everything is in sticky units: the
starts are counted by the scores that reach the bond, not by physical rings.
-/
module

public import TetrominoDeposition.Ages.SlabCut
public import TetrominoDeposition.Ages.SlabScore
public import TetrominoDeposition.Ages.RecordExchangeScore

@[expose] public section

open Set

namespace TetrominoDeposition.Mix.PlainSpace

open Graphical Cell
open Ages (Diagram LineInput)

/-! ### The order for an abstract family of rewards -/

/-- `R y j q` says that a best path from `y` to `j` has reward `q`. The inputs `f`, `g` are within
`ε` of lines of slopes `w < z` on the starts that are reached. The four straight scores are within
`ε` of constants. If the constants are separated the increments are ordered. -/
lemma ordered {R : ℤ → ℤ → ℝ → Prop} {i : ℤ}
    (ex : ∀ {y x : ℤ} {p q : ℝ}, R x i q → R y (i + 1) p → y ≤ x →
      ∃ a b, R y i a ∧ R x (i + 1) b ∧ p + q ≤ a + b)
    {f g F G : ℤ → ℝ} {w β z μ ν ε cw cβ cz : ℝ} (h₁ : w < β) (h₂ : β < z)
    (hF : ∀ j, IsGreatest {v | ∃ y q, R y j q ∧ v = f y + q} (F j))
    (hG : ∀ j, IsGreatest {v | ∃ y q, R y j q ∧ v = g y + q} (G j))
    (hf : ∀ y q, R y (i + 1) q → |f y - w * y - μ| ≤ ε)
    (hg : ∀ y q, R y i q → |g y - z * y - ν| ≤ ε)
    (sw : ∃ y q, R y (i + 1) q ∧ w * (i + 1) + cw - ε ≤ w * y + q)
    (sz : ∃ y q, R y i q ∧ z * i + cz - ε ≤ z * y + q)
    (s₁ : ∀ y q, R y (i + 1) q → β * y + q ≤ β * (i + 1) + cβ + ε)
    (s₀ : ∀ y q, R y i q → β * y + q ≤ β * i + cβ + ε)
    (gap : (cβ - cw) / (β - w) + 4 * ε / (β - w) + 1 ≤
      (cz - cβ) / (z - β) - 4 * ε / (z - β)) :
    F (i + 1) - F i ≤ G (i + 1) - G i := by
  obtain ⟨y,p,hy,ey⟩ := (hF (i + 1)).1
  obtain ⟨x,q,hx,ex'⟩ := (hG i).1
  obtain ⟨y₀,p₀,hy₀,ly⟩ := sw
  obtain ⟨x₀,q₀,hx₀,lx⟩ := sz
  have a₀ := (hF (i + 1)).2 ⟨y₀,p₀,hy₀,rfl⟩
  have b₀ := (hG i).2 ⟨x₀,q₀,hx₀,rfl⟩
  have a₁ := abs_le.1 (hf y p hy)
  have a₂ := abs_le.1 (hf y₀ p₀ hy₀)
  have b₁ := abs_le.1 (hg x q hx)
  have b₂ := abs_le.1 (hg x₀ q₀ hx₀)
  have a₃ := s₁ y p hy
  have b₃ := s₀ x q hx
  have pw : 0 < β - w := sub_pos.2 h₁
  have pz : 0 < z - β := sub_pos.2 h₂
  have up : (y : ℝ) - (i + 1) ≤ (cβ - cw) / (β - w) + 4 * ε / (β - w) := by
    rw [← add_div, le_div_iff₀ pw]
    linarith
  have lo : (cz - cβ) / (z - β) - 4 * ε / (z - β) ≤ (x : ℝ) - i := by
    rw [← sub_div, div_le_iff₀ pz]
    linarith
  have hyx : y ≤ x := by
    have : (y : ℝ) ≤ x := by linarith
    exact_mod_cast this
  obtain ⟨a,b,ha,hb,hab⟩ := ex hx hy hyx
  have hl := (hF i).2 ⟨y,a,ha,rfl⟩
  have hr := (hG (i + 1)).2 ⟨x,b,hb,rfl⟩
  linarith

/-! ### The rewards of the diagram -/

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω} {a p r u : ℝ}

/-- A run cut at the time `a + p`: its height is the greatest value of the older height plus the
reward of the last `r` units. -/
lemma run_max (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hr : 0 ≤ r) (u : ℝ) (j : ℤ) :
    IsGreatest {v | ∃ (y : ℤ) (q : ℝ), X.HasScore (a + p) r 0 y j ω q ∧
      v = (X.score a p u y ω + u * y) + q} (X.score a (p + r) u j ω + u * j) := by
  have up : ∀ (y : ℤ) (q : ℝ), X.HasScore (a + p) r 0 y j ω q →
      (X.score a p u y ω + u * y) + q ≤ X.score a (p + r) u j ω + u * j := by
    intro y q hq
    obtain ⟨x,hx⟩ := Diagram.score_winner hn hd a p u y
    obtain ⟨Q,hQ,hle⟩ := hx.join (hq.tilt u) hn ha hp hr
    have := hQ.le_score hn hd
    linarith
  refine ⟨?_,?_⟩
  · obtain ⟨x,hx⟩ := Diagram.score_winner hn hd a (p + r) u j
    obtain ⟨z,b,c,hb,hc,he⟩ := hx.cut hn ha hp hr
    have h₁ := hb.le_score hn hd
    have h₂ := hc.tilt 0
    refine ⟨z,_,h₂,le_antisymm ?_ (up z _ h₂)⟩
    linarith
  · rintro v ⟨y,q,hq,rfl⟩
    exact up y q hq

/-- Two crossing paths of one slab exchange their starts. -/
lemma exchange_slab (h : Exchange.ExchangeStarts) (hn : good (X.N ω)) {x y i j : ℤ} {q q' : ℝ}
    (hxy : x < y) (hji : j ≤ i) (hp : X.HasScore a r 0 i x ω q)
    (hq : X.HasScore a r 0 j y ω q') :
    ∃ b c, X.HasScore a r 0 j x ω b ∧ X.HasScore a r 0 i y ω c ∧ q + q' ≤ b + c := by
  obtain ⟨k,hk,rfl⟩ := hp
  obtain ⟨m,hm,rfl⟩ := hq
  have hst := (X.slab a r).property
  obtain ⟨cs,hcs⟩ := ((passage_coe hn hst).mp hk).1
  obtain ⟨ds,hds⟩ := ((passage_coe hn hst).mp hm).1
  obtain ⟨es,fs,b,d,he,hf,hb⟩ := h _ _ hn.1 _ _ hst x y hxy cs ds i j k m hcs hds hji
  have h₁ := best_weight (b := marks (X.B ω)) (x := j) (y := x) (q := b) hn hst ⟨es,he⟩
  have h₂ := best_weight (b := marks (X.B ω)) (x := i) (y := y) (q := d) hn hst ⟨fs,hf⟩
  obtain ⟨k',hk'⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h₁))
  obtain ⟨m',hm'⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h₂))
  rw [← hk',WithBot.coe_le_coe] at h₁
  rw [← hm',WithBot.coe_le_coe] at h₂
  refine ⟨_,_,⟨k',hk'.symm,rfl⟩,⟨m',hm'.symm,rfl⟩,?_⟩
  have hle : (k : ℝ) + m ≤ (k' : ℝ) + m' := by
    have : k + m ≤ k' + m' := by omega
    exact_mod_cast this
  linarith only [mul_le_mul_of_nonneg_left hle X.d_pos.le]

/-- **The age order.** Two runs end with the same last `S` units. The older scores are within `ε`
of constants at the starts within `ρ` of the bond, no path of the last `S` units comes from
farther away, and the last scores at the three slopes are within `ε` of the constants. -/
theorem age_order (hx : Exchange.ExchangeStarts) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    {s S a₁ p₁ a₂ p₂ : ℝ} (hS : 0 ≤ S) (ha₁ : 0 ≤ a₁) (hp₁ : 0 ≤ p₁) (ha₂ : 0 ≤ a₂)
    (hp₂ : 0 ≤ p₂) (e₁ : a₁ + p₁ = s) (e₂ : a₂ + p₂ = s) {i : ℤ}
    {w β z μ ν ε ρ cw cβ cz : ℝ} (h₁ : w < β) (h₂ : β < z)
    (reach : ∀ j ∈ ({i, i + 1} : Finset ℤ), ∀ y q, X.HasScore s S 0 y j ω q → |(y : ℝ) - i| ≤ ρ)
    (hf : ∀ y : ℤ, |(y : ℝ) - i| ≤ ρ → |X.score a₁ p₁ w y ω - μ| ≤ ε)
    (hg : ∀ y : ℤ, |(y : ℝ) - i| ≤ ρ → |X.score a₂ p₂ z y ω - ν| ≤ ε)
    (sw : |X.score s S w (i + 1) ω - cw| ≤ ε) (sz : |X.score s S z i ω - cz| ≤ ε)
    (s₁ : |X.score s S β (i + 1) ω - cβ| ≤ ε) (s₀ : |X.score s S β i ω - cβ| ≤ ε)
    (gap : (cβ - cw) / (β - w) + 4 * ε / (β - w) + 1 ≤
      (cz - cβ) / (z - β) - 4 * ε / (z - β)) :
    (X.score a₁ (p₁ + S) w (i + 1) ω + w * ((i + 1 : ℤ) : ℝ)) -
        (X.score a₁ (p₁ + S) w i ω + w * i) ≤
      (X.score a₂ (p₂ + S) z (i + 1) ω + z * ((i + 1 : ℤ) : ℝ)) -
        (X.score a₂ (p₂ + S) z i ω + z * i) := by
  have F := fun j => run_max (r := S) hn hd ha₁ hp₁ hS w j
  have G := fun j => run_max (r := S) hn hd ha₂ hp₂ hS z j
  simp only [e₁] at F
  simp only [e₂] at G
  have best : ∀ (v : ℝ) (j : ℤ), ∃ y q, X.HasScore s S 0 y j ω q ∧
      X.score s S v j ω + v * j ≤ v * y + q := by
    intro v j
    obtain ⟨y,hy⟩ := Diagram.score_winner hn hd s S v j
    exact ⟨y,_,hy.tilt 0,by linarith⟩
  have most : ∀ (v : ℝ) (j y : ℤ) (q : ℝ), X.HasScore s S 0 y j ω q →
      v * y + q ≤ X.score s S v j ω + v * j := by
    intro v j y q hq
    have := (hq.tilt v).le_score hn hd
    linarith
  have c₁ := abs_le.1 sw
  have c₂ := abs_le.1 sz
  have c₃ := abs_le.1 s₁
  have c₄ := abs_le.1 s₀
  refine ordered (R := fun y j q => X.HasScore s S 0 y j ω q) (i := i) ?_ h₁ h₂ F G
    (μ := μ) (ν := ν) (ε := ε) (cw := cw) (cβ := cβ) (cz := cz) ?_ ?_ ?_ ?_ ?_ ?_ gap
  · intro y x p q hq hp hyx
    obtain ⟨b,c,hb,hc,hle⟩ := exchange_slab hx hn (lt_add_one i) hyx hq hp
    exact ⟨b,c,hb,hc,by linarith⟩
  · intro y q hq
    rw [add_sub_cancel_right]
    exact hf y (reach _ (by simp) y q hq)
  · intro y q hq
    rw [add_sub_cancel_right]
    exact hg y (reach _ (by simp) y q hq)
  · obtain ⟨y,q,hq,hle⟩ := best w (i + 1)
    push_cast at hle
    exact ⟨y,q,hq,by linarith⟩
  · obtain ⟨y,q,hq,hle⟩ := best z i
    exact ⟨y,q,hq,by linarith⟩
  · intro y q hq
    have := most β (i + 1) y q hq
    push_cast at this
    linarith
  · intro y q hq
    have := most β i y q hq
    linarith

end TetrominoDeposition.Mix.PlainSpace
