/-
Le Chen. L:mix-a33: the sites of a path at the ages i r. If no launch
falls on such an age, the two layers of the path agree there, and the parts of the path
between consecutive sites are paths of the pieces.
-/
module

public import TetrominoDeposition.Mix.PathPiece
public import TetrominoDeposition.Mix.PathMotionTarget
public import TetrominoDeposition.Cell.PhysicalModulusGridRoutes
import TetrominoDeposition.Cell.PhysicalModulusCutPos
import TetrominoDeposition.Cell.QuietCut
import TetrominoDeposition.Graphical.Cover
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set Topology

namespace TetrominoDeposition.Mix.PathCost

open Ages Graphical Cell PathMotion
open Ages (Diagram)
open Cell.PhysicalModulus

section Route

variable {n : Counts} {b : Bits} {s t r : Time} {cs : List ℤ} {x y q p : ℤ}

/-- Before a time without launches there is a time interval in which no launch covers z. -/
lemma quiet_before (hn : regular n) (hr : ∀ a, ¬ ring n a r) (hr₀ : 0 < r) (m : Marks) (z : ℤ) :
    ∃ l < r, ∀ v ∈ Ioc l r, ¬ cover n m z v := by
  have h1 : ∀ a ∈ Finset.Icc (z-3) z, {v | v ≤ r ∧ ring n a v}ᶜ ∈ 𝓝 r := fun a _ =>
    ((hn a).2.2.2.1 r).isClosed.isOpen_compl.mem_nhds fun h => hr a h.2
  obtain ⟨l, hl, hs⟩ := exists_Ioc_subset_of_mem_nhds
    ((Finset.iInter_mem_sets _).2 h1) ⟨0, hr₀⟩
  refine ⟨l, hl, fun v hv ⟨a, g, hf, hg⟩ => ?_⟩
  have h2 := Finset.mem_Icc.1 (footprint_range g _ hg)
  have ha : a ∈ Finset.Icc (z-3) z := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  exact mem_iInter₂.1 (hs hv) a ha ⟨hv.2, hf.1⟩

lemma stay_of_quiet {m : Marks} {w : Set Time} (hq : ∀ v ∈ w, ¬ cover n m y v)
    (h : Route n m s y w cs x q) : x = y := by
  cases h with
  | stop => rfl
  | step hu fire hit => exact absurd ⟨_, _, fire, hit⟩ (hq _ hu)

/-- If no launch falls on the cut, the site after the cut is also the site before it. -/
lemma layer_ordinary (hn : regular n) (hr : ∀ a, ¬ ring n a r) (hst : r ≤ t) (hsr : s ≤ r)
    (h : Route n (marks b) s y (Ioc s t) cs x q) {e : Bool}
    (hp : modCutPos n (marks b) s t cs x y q r e p) : modOrdCut n (marks b) s t cs x y q r p := by
  cases e with
  | false => exact hp
  | true =>
    rcases hp with ⟨-, hp⟩ | ⟨r₀, hs, hlt, hp⟩
    · exact hp
    obtain ⟨z, hz⟩ := modOrdCut_of_route hsr hst h
    obtain ⟨l, hl, hq⟩ := quiet_before hn hr (bot_le.trans_lt hlt) (marks b) z
    obtain ⟨l₁, e₁, d₁, a₁, h₁, h₂, hc, -⟩ := hp (max l r₀) (le_max_right _ _) (max_lt hl hlt)
      (hs.trans (le_max_right _ _))
    obtain ⟨z', l₂, e₂, a₂, d₂, h₃, h₄, hc', -⟩ := cut_route (max_lt hl hlt).le hst h₁
    obtain ⟨l₃, e₃, d₃, a₃, h₅, -, hc₃, -⟩ := id hz
    have hzz : z' = z := (StripPath.agree h₃ h₅ (e := e₂ ++ e₁) (f := e₃) (by
      rw [← hc₃, hc, hc', List.append_assoc])).1
    subst hzz
    have hpz : p = z' :=
      stay_of_quiet (w := Ioc (max l r₀) r)
        (fun v hv => hq v ⟨(le_max_left _ _).trans_lt hv.1, hv.2⟩) h₄
    rwa [hpz]

end Route

section Grid

variable {S : Type*} [MeasurableSpace S] {X : Diagram S}

/-- Almost surely no launch falls on one of the ages e + j r. -/
lemma quiet_grid (X : Diagram S) (e r : ℝ) :
    ∀ᵐ ω ∂X.law, ∀ (j : ℕ) (a : ℤ), ¬ ring (X.N ω) a (X.physical (e + j * r)) :=
  ae_all_iff.2 fun _ => ae_all_iff.2 fun a => quiet_at X.clocks.1 a _

/-- The sites p i of a path at the ages i r, on any layers, cut it into paths of the pieces. The
piece from p i to p (i+1) starts, forward in time, at the age e + (m - 1 - i) r. -/
lemma sites_chain {ω : S} (hn : regular (X.N ω)) {e r : ℝ} (he : 0 ≤ e) (hr : 0 ≤ r)
    (hq : ∀ (j : ℕ) (a : ℤ), ¬ ring (X.N ω) a (X.physical (e + j * r))) {m : ℕ}
    {cs : List ℤ} {x y q : ℤ} (h : pathOn X e (m * r) ω cs x y q) {b : ℕ → Bool} {p : ℕ → ℤ}
    (hp : ∀ i ≤ m, siteOn X e (m * r) ω cs x y q (i * r) (b i) (p i)) :
    p 0 = y ∧ p m = x ∧ ∃ k : ℕ → ℤ, ∑ i ∈ Finset.range m, k i = q ∧
      ∀ i < m, ∃ l, runs X ω (e + ((m-1-i : ℕ):ℝ) * r) (e + ((m-1-i : ℕ):ℝ) * r + r) l
        (p (i+1)) (p i) (k i) := by
  have hm : 0 ≤ (m:ℝ) * r := mul_nonneg m.cast_nonneg hr
  have hg (j : ℕ) : gridT (X.physical e) (X.physical r) j = X.physical (e + j * r) := by
    induction j with
    | zero => rw [gridT_zero, Nat.cast_zero, zero_mul, add_zero]
    | succ j ih =>
      rw [← gridT_succ, ih, ← X.physical_add (add_nonneg he (mul_nonneg j.cast_nonneg hr)) hr]
      congr 1
      push_cast
      ring
  have ht : X.physical (e + m * r) = X.physical e + X.physical (m * r) := X.physical_add he hm
  have hD : (X.physical (m * r) : ℝ) = m * (X.physical r : ℝ) := by
    simp only [Diagram.physical]
    rw [Real.coe_toNNReal _ (div_nonneg hm X.pos.le), Real.coe_toNNReal _ (div_nonneg hr X.pos.le),
      mul_div_assoc]
  have h' := h
  unfold pathOn at h'
  rw [ht] at h'
  obtain ⟨pos, k, h₀, hM, hk, hs, hpos, -⟩ := grid_route_decomp hD h'
  have hc (i : ℕ) (hi : i ≤ m) : p i = pos (m-i) := by
    have h1 : e + m * r - i * r = e + ((m-i : ℕ):ℝ) * r := by
      rw [Nat.cast_sub hi]
      ring
    have hle : X.physical (e + ((m-i : ℕ):ℝ) * r) ≤ X.physical (e + m * r) :=
      physical_mono X (add_le_add_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le m i) hr) e)
    have hge : X.physical e ≤ X.physical (e + ((m-i : ℕ):ℝ) * r) :=
      physical_mono X (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hr))
    have h2 := hp i hi
    unfold siteOn at h2
    rw [h1] at h2
    have h3 := layer_ordinary hn (hq (m-i)) hle hge h h2
    rw [ht] at h3 hle
    rw [hpos]
    simp only [hg]
    exact (cutPair_site_of_modOrdCut h' ⟨hge, hle⟩ h3).symm
  refine ⟨by rw [hc 0 m.zero_le, Nat.sub_zero, hM], by rw [hc m le_rfl, Nat.sub_self, h₀],
    fun i => k (m-1-i), by rw [Finset.sum_range_reflect, hs], fun i hi => ?_⟩
  obtain ⟨l, hl⟩ := hk (m-1-i) (by omega)
  refine ⟨l, ?_⟩
  have h4 : m - 1 - i + 1 = m - i := by omega
  rw [h4, hg, hg] at hl
  have h5 : e + ((m-1-i : ℕ):ℝ) * r + r = e + ((m-i : ℕ):ℝ) * r := by
    rw [← h4]
    push_cast
    ring
  rw [hc (i+1) hi, hc i hi.le, runs, h5, show m - (i+1) = m - 1 - i by omega]
  exact hl

/-- A path has an ordinary site at each age i r. -/
lemma sites_exist {ω : S} {e r : ℝ} (hr : 0 ≤ r) {m : ℕ} {cs : List ℤ} {x y q : ℤ}
    (h : pathOn X e (m * r) ω cs x y q) :
    ∃ p : ℕ → ℤ, ∀ i ≤ m, siteOn X e (m * r) ω cs x y q (i * r) false (p i) := by
  have hsite : ∀ i : ℕ, ∃ p, i ≤ m → siteOn X e (m * r) ω cs x y q (i * r) false p := by
    intro i
    by_cases hi : i ≤ m
    · have hi' : (i:ℝ) * r ≤ m * r := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hr
      have hi₀ : 0 ≤ (i:ℝ) * r := mul_nonneg i.cast_nonneg hr
      obtain ⟨p, hp⟩ := exists_modCutPos (r := X.physical (e + m * r - i * r)) h
        ⟨physical_mono X (by linarith), physical_mono X (by linarith)⟩ false
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose p hp using hsite
  exact ⟨p, hp⟩

/-- The first ordinary site is the output of the path and the last one is its input. -/
lemma sites_ends {ω : S} {e r : ℝ} {m : ℕ} {cs : List ℤ} {x y q : ℤ} {p : ℕ → ℤ}
    (h : ∀ i ≤ m, siteOn X e (m * r) ω cs x y q (i * r) false (p i)) : p 0 = y ∧ p m = x := by
  constructor
  · have h1 := h 0 m.zero_le
    simp only [siteOn, Nat.cast_zero, zero_mul, sub_zero] at h1
    exact modOrdCut_at_right h1
  · have h1 := h m le_rfl
    simp only [siteOn, add_sub_cancel_right] at h1
    exact modOrdCut_at_left h1

end Grid

end TetrominoDeposition.Mix.PathCost
