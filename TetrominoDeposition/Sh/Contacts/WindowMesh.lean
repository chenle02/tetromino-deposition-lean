/-
Le Chen. All cuts of the regular window, including clocks on the cut. Book, Chapter
20. Adapts Cell.SlabMesh with one unit earned at every decision, including a nonzero move.
-/
module

public import TetrominoDeposition.Sh.Contacts.ShortClock
public import TetrominoDeposition.Cell.SlabMesh

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Cell (EndFixed cell_size)
open Cell.Slab (reach route_short)

def RegularWindow (n : Counts) (s R : Time) (i : ℤ) (ρ h : ℝ) : Prop :=
  (∀ τ : Time, s - R ≤ τ → τ ≤ s → ∀ y z : ℤ, |(y:ℝ) - i| ≤ ρ → |(z:ℝ) - i| ≤ ρ →
    |continuation n τ y - continuation n τ z| ≤ |(y:ℝ) - z| + h) ∧
  ∀ σ τ : Time, s - R ≤ σ → σ ≤ τ → τ ≤ s →
    (∀ y : ℤ, |(y:ℝ) - i| ≤ ρ → continuation n σ y ≤ continuation n τ y ∧
      continuation n τ y - continuation n σ y ≤ 147 * ((τ:ℝ) - σ + h)) ∧
    ∀ (x y q : ℤ) (cs : List ℤ), |(x:ℝ) - i| ≤ ρ ∨ |(y:ℝ) - i| ≤ ρ →
      Route n (Cell.marks full) σ y (Ioc σ τ) cs x q → (cs.length : ℝ) ≤ 147 * ((τ:ℝ) - σ + h)

/-- Tests on an enlarged region at the times of a unit mesh. -/
structure WindowMesh (n : Counts) (s R : Time) (i : ℤ) (T : Set Time) (ρ' x : ℝ) : Prop where
  low : ∀ a ∈ T, s - R ≤ a
  high : ∀ a ∈ T, a ≤ s
  near : ∀ τ : Time, s - R ≤ τ → τ ≤ s → ∃ a ∈ T, ∃ c ∈ T, a ≤ τ ∧ τ ≤ c ∧ (c:ℝ) ≤ a + 1
  depth : ∀ a ∈ T, ∀ c ∈ T, a ≤ c → ∀ (side : EndFixed) (z : ℤ), |(z:ℝ) - i| ≤ ρ' →
    ¬ reach side n a c z ⌈73 * ((c:ℝ) - a + x)⌉₊
  space : ∀ a ∈ T, ∀ y z : ℤ, |(y:ℝ) - i| ≤ ρ' → |(z:ℝ) - i| ≤ ρ' →
    |continuation n a y - continuation n a z| ≤ |(y:ℝ) - z| + x

namespace WindowMesh

variable {n : Counts} {s R : Time} {i : ℤ} {T : Set Time} {ρ ρ' x h : ℝ}

/-- With the square reward the number of launches equals the path score.
The ordinary integer reward q can be smaller. -/
lemma score_route (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n)
    {a c : Time} (hac : a ≤ c) (y : ℤ) :
    ∃ (cs : List ℤ) (z q : ℤ), Route n (Cell.marks full) a y (Ioc a c) cs z q ∧
      continuation n c y = continuation n a z + (cs.length : ℝ) := by
  have H := (hp 1 ⟨zero_le_one, le_rfl⟩).2 n hn full
  have ht : continuation n c y = run 1 n full a (continuation n a) c y := by
    rw [continuation_eq_run hs hn c, continuation_eq_run hs hn a]
    exact congrFun (H.1.2.1 0 a c bot_le hac 0) y
  obtain ⟨z,v,cs,⟨⟨q,hr⟩,hv⟩,he⟩ := ((H.2 a c hac y).2.2.2 (continuation n a)).1
  exact ⟨cs,z,q,hr,by rw [ht,he,hv,reward_full]⟩

lemma short (H : WindowMesh n s R i T ρ' x) {a c σ τ : Time} (ha : a ∈ T)
    (hc : c ∈ T) (h₁ : a ≤ σ) (h₂ : σ ≤ τ) (h₃ : τ ≤ c) {y z q : ℤ} {cs : List ℤ}
    (hz : |(z:ℝ) - i| ≤ ρ' ∨ |(y:ℝ) - i| ≤ ρ')
    (hr : Route n (Cell.marks full) σ y (Ioc σ τ) cs z q) :
    (cs.length:ℝ) ≤ 73 * ((c:ℝ) - a + x) := by
  have hac : a ≤ c := h₁.trans (h₂.trans h₃)
  rcases hz with hz | hy
  · exact (Nat.lt_ceil.1 (route_short (side := .input) hr h₁ h₃ (H.depth a ha c hc hac .input z hz))).le
  · exact (Nat.lt_ceil.1 (route_short (side := .output) hr h₁ h₃ (H.depth a ha c hc hac .output y hy))).le

lemma rise (H : WindowMesh n s R i T ρ' x) (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hρ : ρ + 73 * (R + x) ≤ ρ') (hx : 0 ≤ x)
    {a c : Time} (ha : a ∈ T) (hc : c ∈ T) (hac : a ≤ c) {y : ℤ} (hy : |(y:ℝ) - i| ≤ ρ) :
    continuation n c y - continuation n a y ≤ 146 * ((c:ℝ) - a + x) + x := by
  have hy' : |(y:ℝ) - i| ≤ ρ' :=
    hy.trans ((le_add_of_nonneg_right (mul_nonneg (by norm_num) (add_nonneg (NNReal.coe_nonneg R) hx))).trans hρ)
  obtain ⟨cs,z,q,hr,e⟩ := score_route hp hs hn hac y
  have hl := H.short ha hc le_rfl hac le_rfl (.inr hy') hr
  have hz : |(z:ℝ) - y| ≤ cs.length := by exact_mod_cast (cell_size hr).1
  have hR : (c:ℝ) ≤ a + R := by
    have h₄ : s ≤ a + R := tsub_le_iff_right.1 (H.low a ha)
    exact_mod_cast (H.high c hc).trans h₄
  have hz' : |(z:ℝ) - i| ≤ ρ' := by
    linarith only [abs_sub_le (z:ℝ) y i, hR, hρ, hl, hz, hy]
  linarith only [e, hl, hz, (abs_le.1 (H.space a ha z y hz' hy')).2]

/-- Round outwards to the mesh. Both stays and moves are counted. -/
theorem regular (H : WindowMesh n s R i T ρ' x) (hp : PathMaxima) (hs : ScoreMaxima)
    (hn : good n) (hx : 0 ≤ x) (hρ : ρ + 73 * (R + x) ≤ ρ') (hh : 148 + 148*x ≤ h) :
    RegularWindow n s R i ρ h := by
  have up : ∀ {y : ℤ}, |(y:ℝ) - i| ≤ ρ → |(y:ℝ) - i| ≤ ρ' := fun hy =>
    hy.trans ((le_add_of_nonneg_right (mul_nonneg (by norm_num) (add_nonneg (NNReal.coe_nonneg R) hx))).trans hρ)
  refine ⟨fun τ h₁ h₂ => ?_,fun σ τ h₁ h₂ h₃ =>
    ⟨fun y hy => ⟨continuation_mono hp hs hn h₂ y,?_⟩,?_⟩⟩
  · obtain ⟨a,ha,c,hc,h₃,h₄,h₅⟩ := H.near τ h₁ h₂
    have one (y z : ℤ) (hy : |(y:ℝ) - i| ≤ ρ) (hz : |(z:ℝ) - i| ≤ ρ) :
        continuation n τ y - continuation n τ z ≤ |(y:ℝ) - z| + h := by
      have g₁ := continuation_mono hp hs hn h₄ y
      have g₂ := continuation_mono hp hs hn h₃ z
      have g₃ := H.rise hp hs hn hρ hx ha hc (h₃.trans h₄) hy
      have g₄ := (abs_le.1 (H.space a ha y z (up hy) (up hz))).2
      linarith only [g₁,g₂,g₃,g₄,h₅,hh]
    intro y z hy hz
    rw [abs_le]
    have g := one z y hz hy
    rw [abs_sub_comm] at g
    exact ⟨by linarith only [g],one y z hy hz⟩
  all_goals
    obtain ⟨a,ha,a',-,g₁,g₂,g₃⟩ := H.near σ h₁ (h₂.trans h₃)
    obtain ⟨c',-,c,hc,g₄,g₅,g₆⟩ := H.near τ (h₁.trans h₂) h₃
    have k₁ : (σ:ℝ) ≤ a' := by exact_mod_cast g₂
    have k₂ : (c':ℝ) ≤ τ := by exact_mod_cast g₄
    have k₀ : (σ:ℝ) ≤ τ := by exact_mod_cast h₂
    have k₃ : (c:ℝ) - a + x ≤ (τ:ℝ) - σ + h := by linarith only [g₃,g₆,k₁,k₂,hh,hx]
  · have g₇ := H.rise hp hs hn hρ hx ha hc (g₁.trans (h₂.trans g₅)) hy
    have g₈ := continuation_mono hp hs hn g₁ y
    have g₉ := continuation_mono hp hs hn g₅ y
    linarith only [g₇,g₈,g₉,k₀,k₃,hx,hh]
  · intro z y q cs hz hr
    have g₇ := H.short ha hc g₁ h₂ g₅ (hz.imp up up) hr
    linarith only [g₇,k₃,k₀,hx,hh]

end WindowMesh
end TetrominoDeposition.Sh.Contacts
