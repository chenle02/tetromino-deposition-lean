/-
Le Chen. The clause `paths`: at a radius where the shell tests hold, all four assignments
are regular, have no launch at the times of the windows and pass test 1 of X10. Book, Chapter
16, with P:tt-shells.
-/
module

public import TetrominoDeposition.Exchange.Radii.Halves
public import TetrominoDeposition.Shells.Variables.Paths

@[expose] public section
noncomputable section

open MeasureTheory Filter Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Variables
open Cell (AxisZ Copies Horizon Tag refill)
open Match (hole assigned Bounds Tested Admitted)

/-- The constants of P:tt-shells at time radius 8 and gap 1/16, for the constant Z of the
tests. They come before the tests Φ, the return time h before the size n. -/
theorem path_bounds {S : Scales} {v σ d e P : ℝ} {U : Readers} {good' : ℝ → Set Copies}
    (hp : PathBounds S.B v U good' σ d e P) {Z : ℝ} (hZ : 1 ≤ Z) :
    ∃ E : Bounds, ∀ Φ : Finset (ℝ × ℝ × ℝ), (∀ φ ∈ Φ, 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2) →
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h ≤ h₁ → ∀ᶠ n : ℝ in atTop,
        ∀ D, 1 ≤ D → ∀ j, n ^ d ≤ Variables.radius j → Variables.radius j ≤ n ^ e →
          ∀ z ∈ good' D, z ∈ good U σ Z D j → ∀ L : List ℕ, (∀ l ∈ L, l ≤ j) → ∀ i,
            Tested E Φ S v (Variables.radius j) h (n ^ P) (side i (assign S.B D L z)) := by
  classical
  obtain ⟨C, k, hC, H⟩ := hp Z 8 (1/16) hZ (by norm_num) (by norm_num)
  let ok (φ : ℝ × ℝ × ℝ) : Prop := 1 ≤ φ.1 ∧ 1 ≤ φ.2.1 ∧ 0 < φ.2.2
  let δ (K A η : ℝ) : ℝ := if g : ok (K,A,η) then (H K A g.1 g.2.1 η g.2.2).choose else 1
  have hδ (φ : ℝ × ℝ × ℝ) (g : ok φ) := (H φ.1 φ.2.1 g.1 g.2.1 φ.2.2 g.2.2).choose_spec
  have eδ (φ : ℝ × ℝ × ℝ) (g : ok φ) :
      δ φ.1 φ.2.1 φ.2.2 = (H φ.1 φ.2.1 g.1 g.2.1 φ.2.2 g.2.2).choose := dite_eq_left g
  refine ⟨⟨C, k, δ, hC, fun K A η h1 h2 h3 => ?_⟩, fun Φ hΦ => ?_⟩
  · rw [eδ (K,A,η) ⟨h1, h2, h3⟩]
    exact (hδ (K,A,η) ⟨h1, h2, h3⟩).1
  have hmin : ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ φ ∈ Φ, h₁ ≤ δ φ.1 φ.2.1 φ.2.2 := by
    have hpos : ∀ φ ∈ Φ, 0 < δ φ.1 φ.2.1 φ.2.2 := fun φ hφ => by
      rw [eδ φ (hΦ φ hφ)]; exact (hδ φ (hΦ φ hφ)).1
    rcases Φ.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨ψ, h1, h2⟩ := Φ.exists_min_image (fun φ => δ φ.1 φ.2.1 φ.2.2) hne
      exact ⟨_, hpos ψ h1, h2⟩
  obtain ⟨h₁, h1, h2⟩ := hmin
  refine ⟨h₁, h1, fun h h3 h4 => ?_⟩
  have key : ∀ φ ∈ Φ, ∀ᶠ n : ℝ in atTop, OnGood S.B U good' σ Z d e n fun X o r w b =>
      (BoundedPaths X o v r w b 8 φ.1 φ.2.1 (C*(1+φ.1+φ.2.1)^k) (δ φ.1 φ.2.1 φ.2.2) φ.2.2 ∧
        Connections X o v r w b 8 φ.1 (1/16) (C*(1+φ.1+φ.2.1)^k) (δ φ.1 φ.2.1 φ.2.2) φ.2.2 ∧
        LongPaths X o v r w b 8 φ.1 (C*(1+φ.1+φ.2.1)^k) (δ φ.1 φ.2.1 φ.2.2) φ.2.2 (n ^ P)) ∧
      Returns X o v r w b φ.1 h φ.2.2 := by
    intro φ hφ
    have h5 := h4.trans (h2 φ hφ)
    rw [eδ φ (hΦ φ hφ)] at h5 ⊢
    filter_upwards [(hδ φ (hΦ φ hφ)).2.1, (hδ φ (hΦ φ hφ)).2.2 h h3 h5] with n a1 a2
    exact fun D hD j j1 j2 z hz hg L hL i o =>
      ⟨a1 D hD j j1 j2 z hz hg L hL i o, a2 D hD j j1 j2 z hz hg L hL i o⟩
  filter_upwards [(Finset.eventually_all Φ).2 key] with n hn
  intro D hD j j1 j2 z hz hg L hL i o φ hφ
  obtain ⟨⟨b1, b2, b3⟩, b4⟩ := hn φ hφ D hD j j1 j2 z hz hg L hL i o
  exact ⟨b1, b2, b3, b4⟩

/-- The assignments of X10 are assignments of the shell estimates. -/
lemma assigned_assign (S : Scales) (D : ℝ) (j : ℕ) (z : Copies) (k l : Bool) :
    ∃ L : List ℕ, (∀ i ∈ L, i ≤ j) ∧
      assigned S (Variables.radius j) D z k l = side k (assign S.B D L z) := by
  unfold assigned
  split_ifs with h
  · exact ⟨[], by simp, rfl⟩
  · refine ⟨[j], by simp, ?_⟩
    rw [hole_cylinder]
    rfl

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs}

/-- All assignments about a good point are regular, and a launch comes from one of the copies. -/
lemma assigned_regular (hC : Translates C) (op : Operations C A G swap fill) {S : Scales}
    {r D : ℝ} {z : Pairs} (hz : z ∈ G) (k l : Bool) :
    RegularAxis (assigned S r D (view C A z) k l) ∧ ∀ t p,
      Launch (assigned S r D (view C A z) k l) t p → ∃ i, Launch (side i (view C A z)) t p := by
  have r0 := view_regular hC A z
  unfold assigned
  split_ifs with h
  · exact ⟨r0 k, fun t p g => ⟨k, g⟩⟩
  · have r1 := view_regular hC A (swap (hole S r D 1) z) k
    rw [(op.swap_good (hole S r D 1) z hz).2] at r1
    refine ⟨r1, fun t p g => ?_⟩
    cases k
    · have := (Ops.refill_launch (r0 false) (r0 true) r1 t p).1 g
      split_ifs at this
      exacts [⟨true, this⟩, ⟨false, this⟩]
    · have := (Ops.refill_launch (r0 true) (r0 false) r1 t p).1 g
      split_ifs at this
      exacts [⟨false, this⟩, ⟨true, this⟩]

/-- The points where the clause `paths` can be read from the shell tests: good, with the view in
the good set of H13 and no launch at the times ±hr of the windows. -/
def Plain (C : ℝ → ℤ → AxisZ → AxisZ) (A : ℝ) (G : Set Pairs) (good' : Set Copies) (t : ℝ) :
    Set Pairs :=
  {z | z ∈ G ∧ view C A z ∈ good' ∧
    ∀ k p, ¬ Launch (side k (view C A z)) (-t) p ∧ ¬ Launch (side k (view C A z)) t p}

theorem plain_ae {α : unitInterval} {μ : Measure Clock} [IsProbabilityMeasure μ]
    {N : Clock → Graphical.Counts} {B : Clock → Cell.Bits} {τ : Measure Cut}
    [IsProbabilityMeasure τ] (Rd : Reads α μ N B) (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2))
    (law : OperationLaws C A G swap fill μ τ) {good' : Set Copies}
    (h : ∀ᵐ w ∂(μ.prod μ).prod (μ.prod μ), sampled (Cell.stored N B) w ∈ good') (t : ℝ) :
    ∀ᵐ z ∂Ordered.jointLaw τ μ, z ∈ Plain C A G good' t := by
  filter_upwards [law.full, view_ae (A := A) (τ := τ) Rd hC hm (halves_ae Rd h),
    quiet_lens (A := A) (τ := τ) Rd hC hm (-t), quiet_lens (A := A) (τ := τ) Rd hC hm t]
    with z h1 h2 h3 h4
  refine ⟨h1, h2, fun k p => ⟨?_, ?_⟩⟩
  · have := h3 k p; cases k <;> exact this
  · have := h4 k p; cases k <;> exact this

/-- The clause `paths` at one radius, from the conclusion of `path_bounds` there. -/
theorem paths_admitted (hC : Translates C) (op : Operations C A G swap fill) {S : Scales}
    {E : Bounds} {Φ : Finset (ℝ × ℝ × ℝ)} {v D h Rmax σ Z : ℝ} {U : Readers} {j : ℕ}
    {good' : Set Copies}
    (H : ∀ z ∈ good', z ∈ good U σ Z D j → ∀ L : List ℕ, (∀ l ∈ L, l ≤ j) → ∀ i,
      Tested E Φ S v (Variables.radius j) h Rmax (side i (assign S.B D L z))) {z : Pairs}
    (hz : z ∈ Plain C A G good' (h * Variables.radius j)) (hg : view C A z ∈ good U σ Z D j) :
    Admitted E Φ S v (Variables.radius j) D h Rmax (view C A z) := by
  intro k l
  obtain ⟨h1, h2⟩ := assigned_regular (S := S) (r := Variables.radius j) (D := D) hC op hz.1 k l
  refine ⟨h1, fun p => ⟨fun g => ?_, fun g => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := h2 _ p g
    exact (hz.2.2 i p).1 hi
  · obtain ⟨i, hi⟩ := h2 _ p g
    exact (hz.2.2 i p).2 hi
  · obtain ⟨L, hL, e⟩ := assigned_assign S D j (view C A z) k l
    rw [e]
    exact H _ hz.2.1 hg L hL k

end TetrominoDeposition.Exchange.Radii
