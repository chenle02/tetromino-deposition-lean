/-
Le Chen. The regular region from tests at the times of a mesh: heights at two sites, heights
at two times, and the number of launches of a path in both directions of time. Book, Chapter
15.
-/
module

public import TetrominoDeposition.Cell.SlabTarget
public import TetrominoDeposition.Cell.PowerSegmentCut
public import TetrominoDeposition.Cell.PowerSegmentProfile
public import TetrominoDeposition.Cell.GridHits
public import TetrominoDeposition.Cell.RouteSize
public import TetrominoDeposition.Cell.Stay
public import TetrominoDeposition.Cell.Extent

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical SpatialTest IncrementSupply Traced

namespace Slab

variable {n : Counts} {B : Bits} {s : Time}

/-- The search with the offsets of the one-cell catalogue. -/
def reach (side : EndFixed) (n : Counts) (a c : Time) (z : ℤ) (k : ℕ) : Prop :=
  seek side n {0} {-1,0,1} a c z k

lemma reach_widen {side : EndFixed} {a a' c c' : Time} {z : ℤ} {k : ℕ}
    (h : reach side n a c z k) (ha : a' ≤ a) (hc : c ≤ c') : reach side n a' c' z k := by
  cases side with
  | output => exact series_widen h ha (Ioc_subset_Ioc ha hc)
  | input => exact ahead_widen h ha hc

lemma reach_drop {side : EndFixed} {a c : Time} {z : ℤ} {j k : ℕ} (hjk : j ≤ k)
    (h : reach side n a c z k) : reach side n a c z j := by
  induction hjk with
  | refl => exact h
  | step _ ih =>
    refine ih ?_
    cases side with
    | output => exact series_drop h
    | input => exact ahead_drop h

/-- A path is shorter than a failed search from either of its ends. -/
lemma route_short {side : EndFixed} {a σ τ c : Time} {x y q : ℤ} {cs : List ℤ} {k : ℕ}
    (hr : Route n (marks B) σ y (Ioc σ τ) cs x q) (ha : a ≤ σ) (hc : τ ≤ c)
    (hk : ¬ reach side n a c (side.pin x y) k) : cs.length < k := by
  by_contra hle
  exact hk (reach_drop (not_lt.1 hle) (reach_widen (route_search (cell_fit B) hr side) ha hc))

lemma rest_eq (hn : good n) (b : Marks) (τ : Time) (z : ℤ) :
    rest n b τ z = flow realStep n b 0 (initialLine 0) τ z := rest_flat hn b τ z

/-- Heights at rest increase in time. -/
lemma rest_mono (hn : good n) (b : Marks) {σ τ : Time} (h : σ ≤ τ) (y : ℤ) :
    rest n b σ y ≤ rest n b τ y := by
  have hs := passage_stay (b := b) (y := y) hn h
  obtain ⟨q,hq⟩ := WithBot.ne_bot_iff_exists.1 (ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe 0) hs))
  rw [← hq] at hs
  have h0 : (0:ℤ) ≤ q := by exact_mod_cast hs
  have h1 := passage_le_flow hn (initialLine 0) h hq.symm
  rw [rest_eq hn, rest_eq hn]
  have : (0:ℝ) ≤ q := by exact_mod_cast h0
  linarith

/-- The height at (τ,y) is the reward of some path plus the height where it ends. -/
lemma rest_path (hn : good n) (b : Marks) {σ τ : Time} (h : σ ≤ τ) (y : ℤ) :
    ∃ (cs : List ℤ) (x q : ℤ), Route n b σ y (Ioc σ τ) cs x q ∧
      rest n b τ y = q + rest n b σ x := by
  obtain ⟨⟨cs,x,q⟩,hr,e⟩ := (profile_max (b := b) (s := σ) (t := τ) (y := y) hn
    (flow realStep n b 0 (initialLine 0) σ)).1
  refine ⟨cs,x,q,hr,?_⟩
  rw [rest_eq hn, rest_eq hn, flow_comp reads_real hn b (initialLine 0) (zero_le (a := σ)) h,
    ← e]
  exact add_comm _ _

/-- The tests at the times of a mesh T in [s − R, s], for the sites within ρ' of i. -/
structure MeshTests (n : Counts) (B : Bits) (s R : Time) (i : ℤ) (T : Set Time)
    (ρ' x C : ℝ) : Prop where
  low : ∀ a ∈ T, s - R ≤ a
  high : ∀ a ∈ T, a ≤ s
  near : ∀ τ : Time, s - R ≤ τ → τ ≤ s → ∃ a ∈ T, ∃ c ∈ T, a ≤ τ ∧ τ ≤ c ∧ (c:ℝ) ≤ a + 1
  depth : ∀ a ∈ T, ∀ c ∈ T, a ≤ c → ∀ (side : EndFixed) (z : ℤ), |(z:ℝ) - i| ≤ ρ' →
    ¬ reach side n a c z ⌈C * ((c:ℝ) - a + x)⌉₊
  space : ∀ a ∈ T, ∀ y z : ℤ, |(y:ℝ) - i| ≤ ρ' → |(z:ℝ) - i| ≤ ρ' →
    |rest n (marks B) a y - rest n (marks B) a z| ≤ |(y:ℝ) - z| + x

variable {R : Time} {i : ℤ} {T : Set Time} {ρ ρ' x C h : ℝ}

/-- The number of launches between two times of the mesh, from either end. -/
lemma MeshTests.short (H : MeshTests n B s R i T ρ' x C) {a c σ τ : Time} (ha : a ∈ T)
    (hc : c ∈ T) (h₁ : a ≤ σ) (h₂ : σ ≤ τ) (h₃ : τ ≤ c) {y z q : ℤ} {cs : List ℤ}
    (hz : |(z:ℝ) - i| ≤ ρ' ∨ |(y:ℝ) - i| ≤ ρ')
    (hr : Route n (marks B) σ y (Ioc σ τ) cs z q) :
    (cs.length:ℝ) ≤ C * ((c:ℝ) - a + x) := by
  have hac : a ≤ c := h₁.trans (h₂.trans h₃)
  rcases hz with hz | hy
  · exact (Nat.lt_ceil.1 (route_short (side := .input) hr h₁ h₃ (H.depth a ha c hc hac .input z hz))).le
  · exact (Nat.lt_ceil.1 (route_short (side := .output) hr h₁ h₃ (H.depth a ha c hc hac .output y hy))).le

/-- Heights at two times of the mesh. -/
lemma MeshTests.rise (H : MeshTests n B s R i T ρ' x C) (hn : good n) (hC : 0 ≤ C)
    (hρ : ρ + C * (R + x) ≤ ρ') (hx : 0 ≤ x) {a c : Time} (ha : a ∈ T) (hc : c ∈ T) (hac : a ≤ c)
    {y : ℤ} (hy : |(y:ℝ) - i| ≤ ρ) :
    rest n (marks B) c y - rest n (marks B) a y ≤ 2 * C * ((c:ℝ) - a + x) + x := by
  have hRx : 0 ≤ C * ((R:ℝ) + x) := mul_nonneg hC (add_nonneg R.2 hx)
  have hy' : |(y:ℝ) - i| ≤ ρ' := by linarith
  obtain ⟨cs,z,q,hr,e⟩ := rest_path hn (marks B) hac y
  have hl := H.short ha hc le_rfl hac le_rfl (.inr hy') hr
  obtain ⟨h₁,-,h₃⟩ := cell_size hr
  have h₁' : |(z:ℝ) - y| ≤ cs.length := by exact_mod_cast h₁
  have h₃' : (q:ℝ) ≤ cs.length := by exact_mod_cast h₃
  have hR : (c:ℝ) - a ≤ R := by
    have h₄ : s ≤ a + R := tsub_le_iff_right.1 (H.low a ha)
    have h₅ : (c:ℝ) ≤ a + R := by exact_mod_cast (H.high c hc).trans h₄
    linarith
  have hm : C * ((c:ℝ) - a + x) ≤ C * (R + x) := mul_le_mul_of_nonneg_left (by linarith) hC
  have hz : |(z:ℝ) - i| ≤ ρ' := by
    have := abs_sub_le (z:ℝ) y i
    linarith
  have hs := (abs_le.1 (H.space a ha z y hz hy')).2
  linarith

/-- The regular region. The allowance x of the tests is a small multiple of h. -/
theorem MeshTests.smooth (H : MeshTests n B s R i T ρ' x C) (hn : good n) (hC : 1 ≤ C)
    (hx : 0 ≤ x) (hρ : ρ + C * (R + x) ≤ ρ') (hh : 2 * C + 2 + (2 * C + 2) * x ≤ h) :
    Smooth n B s R i ρ h (2 * C + 1) := by
  have hC0 : 0 ≤ C := by linarith
  have hRx : 0 ≤ C * ((R:ℝ) + x) := mul_nonneg hC0 (add_nonneg R.2 hx)
  have up : ∀ {y : ℤ}, |(y:ℝ) - i| ≤ ρ → |(y:ℝ) - i| ≤ ρ' := fun hy => by linarith
  have hxh : 2 + x ≤ h := by nlinarith
  refine ⟨fun τ h₁ h₂ => ?_,fun σ τ h₁ h₂ h₃ => ⟨fun y hy => ⟨rest_mono hn _ h₂ y,?_⟩,?_⟩⟩
  · obtain ⟨a,ha,c,hc,h₃,h₄,h₅⟩ := H.near τ h₁ h₂
    have one : ∀ y z : ℤ, |(y:ℝ) - i| ≤ ρ → |(z:ℝ) - i| ≤ ρ →
        rest n (marks B) τ y - rest n (marks B) τ z ≤ |(y:ℝ) - z| + h := by
      intro y z hy hz
      have g₁ := rest_mono hn (marks B) h₄ y
      have g₂ := rest_mono hn (marks B) h₃ z
      have g₃ := H.rise hn hC0 hρ hx ha hc (h₃.trans h₄) hy
      have g₄ := (abs_le.1 (H.space a ha y z (up hy) (up hz))).2
      have g₅ : 2 * C * ((c:ℝ) - a + x) ≤ 2 * C * (1 + x) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    intro y z hy hz
    rw [abs_le]
    have g := one z y hz hy
    rw [abs_sub_comm] at g
    exact ⟨by linarith,one y z hy hz⟩
  all_goals
    obtain ⟨a,ha,a',-,g₁,g₂,g₃⟩ := H.near σ h₁ (h₂.trans h₃)
    obtain ⟨c',-,c,hc,g₄,g₅,g₆⟩ := H.near τ (h₁.trans h₂) h₃
    have k₁ : (σ:ℝ) ≤ a' := by exact_mod_cast g₂
    have k₂ : (c':ℝ) ≤ τ := by exact_mod_cast g₄
    have k₀ : (σ:ℝ) ≤ τ := by exact_mod_cast h₂
    have k₃ : (c:ℝ) - a + x ≤ (τ:ℝ) - σ + h := by linarith
  · have g₇ := H.rise hn hC0 hρ hx ha hc (g₁.trans (h₂.trans g₅)) hy
    have g₈ := rest_mono hn (marks B) g₁ y
    have g₉ := rest_mono hn (marks B) g₅ y
    have m := mul_le_mul_of_nonneg_left k₃ (show 0 ≤ 2 * C by linarith)
    linarith
  · intro z y q cs hz hr
    have g₇ := H.short ha hc g₁ h₂ g₅ (hz.imp up up) hr
    have m := mul_le_mul_of_nonneg_left k₃ hC0
    have : 0 ≤ (C + 1) * ((τ:ℝ) - σ + h) := mul_nonneg (by linarith) (by linarith)
    linarith

end Slab

end TetrominoDeposition.Cell
