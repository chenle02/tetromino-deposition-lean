/-
Le Chen. Proof of L:mix-redraw, third part: the noise along a path is the
limit of its sums over the cells of a fine grid. A cell in which the path makes a step is
skipped, so the jumps of the noise at the rings do not enter. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RedrawRoute

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

open Graphical Cell

variable {n : Counts} {w : Noise} {q q' : ℝ} {a s t T v : Time} {e : Bool} {x y y' : ℤ}
  {c d : List ℤ}

lemma right_close {f : Time → ℝ} (hf : IsCadlag f) (v : Time) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s, v ≤ s → (s : ℝ) ≤ v + δ → |f s - f v| ≤ ε := by
  have h : ContinuousWithinAt f (Ici v) v := by
    have := hf.isRightContinuous v
    exact continuousWithinAt_Ioi_iff_Ici.mp this
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp h ε hε
  refine ⟨δ / 2, half_pos hδ, fun s hs hd => (h hs ?_).le⟩
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs))]
  linarith

lemma left_close {f : Time → ℝ} (hf : IsCadlag f) (t : Time) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s < t, (t : ℝ) - δ ≤ s → |f s - leftLim f t| ≤ ε := by
  by_cases hbot : 𝓝[<] t = ⊥
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    exact ((nhdsLT_neBot_of_exists_lt ⟨s, hs⟩).ne hbot).elim
  have : (𝓝[<] t).NeBot := ⟨hbot⟩
  obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT t
  rw [leftLim_eq_of_tendsto hl]
  obtain ⟨δ, hδ, h⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hl) ε hε
  refine ⟨δ / 2, half_pos hδ, fun s hs hd => (h hs ?_).le⟩
  rw [NNReal.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs))]
  linarith

/-- A path cut earlier follows a prefix of the word. -/
lemma NoiseRoute.restrict (h : NoiseRoute 0 n w a e T x c y q) (has : a ≤ s) :
    ∃ d' y' q', NoiseRoute 0 n w s e T x d' y' q' ∧ d' <+: c := by
  have mono {e : Bool} {T u : Time} (hu : u ∈ window e s T) : u ∈ window e a T := by
    cases e <;> exact ⟨has.trans_lt hu.1, hu.2⟩
  induction h with
  | stop no => exact ⟨_, _, _, .stop fun u hu => no u (mono hu), List.nil_prefix⟩
  | @step e T x u i rest y q hu hit last hi tail ih =>
    by_cases hs : s < u
    · obtain ⟨d', y', q', h', hp⟩ := ih
      refine ⟨_, _, _, .step ?_ hit (fun v hv => last v (mono hv)) hi h',
        List.cons_prefix_cons.mpr ⟨rfl, hp⟩⟩
      cases e <;> exact ⟨hs, hu.2⟩
    · refine ⟨_, _, _, .stop fun v hv hr => hs ?_, List.nil_prefix⟩
      exact (before_window hv).trans_le (last v (mono hv) hr)

/-- One term of the sum: zero if the path makes a step in the cell. -/
def cellTerm (g : ℕ → Time) (K : ℕ → ℕ) (S : ℕ → ℤ) (w : Noise) (i : ℕ) : ℝ :=
  if K i = K (i+1) then w (S i) (g i) - w (S i) (g (i+1)) else 0

/-- The position at each grid age: K counts the steps, S is the site. -/
def tracks (n : Counts) (w : Noise) (e : Bool) (t : Time) (x : ℤ) (d : List ℤ) (g : ℕ → Time)
    (K : ℕ → ℕ) (S : ℕ → ℤ) (k₀ i : ℕ) : Prop :=
  ∃ d' y' q', NoiseRoute 0 n w (g i) e t x d' y' q' ∧ d' <+: d ∧ K i = k₀ + d'.length ∧ S i = y'

lemma sum_still {g : ℕ → Time} {K : ℕ → ℕ} {S : ℕ → ℤ} {b k k₀ : ℕ} (hbk : b ≤ k)
    (h : ∀ i, b ≤ i → i ≤ k → K i = k₀ ∧ S i = x) :
    ∑ i ∈ Finset.Ico b k, cellTerm g K S w i = w x (g b) - w x (g k) := by
  have hT : ∑ i ∈ Finset.Ico b k, (w x (g i) - w x (g (i+1))) = w x (g b) - w x (g k) := by
    induction k, hbk using Nat.le_induction with
    | base => simp
    | succ k hbk ih =>
      rw [Finset.sum_Ico_succ_top hbk, ih fun i h1 h2 => h i h1 (h2.trans k.le_succ)]
      ring
  rw [← hT]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
  rw [cellTerm, (h i h1 h2.le).1, (h (i+1) (h1.trans i.le_succ) h2).1, (h i h1 h2.le).2]
  simp

/-- The latest age and the start of the grid agree, up to δ if the age itself is not read. -/
def startsNear (e : Bool) (t s : Time) (δ : ℝ) : Prop :=
  if e then s = t else s < t ∧ (t : ℝ) - δ ≤ s

lemma top_close (hw : IsCadlag (w x)) (e : Bool) (t : Time) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s, startsNear e t s δ → |w x s - topValue e (w x) t| ≤ ε := by
  cases e with
  | true => exact ⟨1, one_pos, fun s hs => by
      obtain rfl : s = t := hs
      simpa [top_closed] using hε.le⟩
  | false =>
    obtain ⟨δ, hδ, h⟩ := left_close hw t hε
    exact ⟨δ, hδ, fun s hs => h s hs.1 hs.2⟩

lemma startsNear.mono {δ δ' : ℝ} (h : startsNear e t s δ) (hδ : δ ≤ δ') : startsNear e t s δ' := by
  cases e with
  | true => exact h
  | false => exact ⟨h.1, by linarith [h.2]⟩

/-- The sums over the grid converge to the noise along the path. -/
theorem grid_limit (hw : ∀ i, IsCadlag (w i)) (h : NoiseRoute 0 n w v e t x d y q) :
    ∀ ε > 0, ∃ δ > 0, ∀ (g : ℕ → Time) (K : ℕ → ℕ) (S : ℕ → ℤ) (b k k₀ : ℕ), Antitone g →
      b ≤ k → (∀ i, (g i : ℝ) - g (i+1) ≤ δ) → v ≤ g k → (g k : ℝ) ≤ v + δ →
      startsNear e t (g b) δ →
      (∀ i, b ≤ i → i ≤ k → tracks n w e t x d g K S k₀ i) →
      |∑ i ∈ Finset.Ico b k, cellTerm g K S w i - q| ≤ ε := by
  induction h with
  | @stop e t x no =>
    intro ε hε
    obtain ⟨δ₁, h1, hr⟩ := right_close (hw x) v (half_pos hε)
    obtain ⟨δ₂, h2, hl⟩ := top_close (hw x) e t (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min h1 h2, fun g K S b k k₀ hg hbk _ hvk hkv hb ht => ?_⟩
    rw [sum_still (k₀ := k₀) (x := x) hbk]
    · have a1 := hr (g k) hvk (hkv.trans (by linarith [min_le_left δ₁ δ₂]))
      have a2 := hl (g b) (hb.mono (min_le_right _ _))
      rw [abs_le] at *
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    · intro i hi hik
      obtain ⟨d', y', q', hd, hp, hK, hS⟩ := ht i hi hik
      obtain rfl := List.prefix_nil.mp hp
      cases hd with
      | stop _ => exact ⟨by simpa using hK, hS⟩
  | @step e t x u i rest y q hu hit last hi tail ih =>
    intro ε hε
    obtain ⟨δ₀, h0, hq⟩ := ih (ε / 3) (by positivity)
    obtain ⟨δ₁, h1, hr⟩ := right_close (hw x) u (ε := ε / 3) (by positivity)
    obtain ⟨δ₂, h2, hl⟩ := top_close (hw x) e t (ε := ε / 3) (by positivity)
    have hvu : (v : ℝ) < u := NNReal.coe_lt_coe.mpr (before_window hu)
    obtain ⟨δ₃, h3, hs3⟩ : ∃ δ₃ > 0, ∀ s, startsNear e t s δ₃ → u ≤ s := by
      cases e with
      | true => exact ⟨1, one_pos, fun s hs => (hu.2 : u ≤ t).trans_eq (show s = t from hs).symm⟩
      | false =>
        have hut : (u : ℝ) < t := NNReal.coe_lt_coe.mpr hu.2
        exact ⟨t - u, sub_pos.mpr hut, fun s hs => NNReal.coe_le_coe.mp (by linarith [hs.2])⟩
    let δ := min (min δ₀ δ₁) (min (min δ₂ δ₃) ((u - v) / 2))
    have d0 : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    have d1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
    have d2 : δ ≤ δ₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have d3 : δ ≤ δ₃ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have d4 : δ ≤ (u - v) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hδ : 0 < δ := lt_min (lt_min h0 h1) (lt_min (lt_min h2 h3) (by linarith))
    refine ⟨δ, hδ, fun g K S b k k₀ hg hbk hm hvk hkv hb ht => ?_⟩
    have hbu : u ≤ g b := hs3 _ (hb.mono d3)
    have hku : g k < u := NNReal.coe_lt_coe.mp (by linarith)
    -- the first grid age below the ring
    have hex : ∃ j, b ≤ j ∧ g j < u := ⟨k, hbk, hku⟩
    classical
    obtain ⟨hbj, hju⟩ := Nat.find_spec hex
    have hmin : ∀ m < Nat.find hex, ¬ (b ≤ m ∧ g m < u) := fun m hm => Nat.find_min hex hm
    have hjk : Nat.find hex ≤ k := Nat.find_min' hex ⟨hbk, hku⟩
    generalize Nat.find hex = j at hbj hju hmin hjk
    have hbj' : b < j := lt_of_le_of_ne hbj fun h => (h ▸ hju).not_ge hbu
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hbm : b ≤ m := by omega
    have hum : u ≤ g m := not_lt.mp fun h => hmin m m.lt_succ_self ⟨hbm, h⟩
    -- before the ring the path has not moved
    have early : ∀ l, b ≤ l → l ≤ m → K l = k₀ ∧ S l = x := by
      intro l hl hlm
      obtain ⟨d', y', q', hd, hp, hK, hS⟩ := ht l hl (by omega)
      have hul : u ≤ g l := hum.trans (hg hlm)
      cases hd with
      | stop _ => exact ⟨by simpa using hK, hS⟩
      | step hu' hit' =>
        have h1 := before_window hu'
        have h2 := last _ (show _ ∈ window e v t by
          cases e <;> exact ⟨(before_window hu).trans_le (hul.trans h1.le), hu'.2⟩) hit'
        exact ((hul.trans_lt h1).not_ge h2).elim
    -- after the ring it follows the rest
    have later : ∀ l, m + 1 ≤ l → l ≤ k →
        tracks n w false u (x + i) rest g K S (k₀ + 1) l := by
      intro l hl hlk
      obtain ⟨d', y', q', hd, hp, hK, hS⟩ := ht l (by omega) hlk
      have hlu : g l < u := (hg hl).trans_lt hju
      have hmem : u ∈ window e (g l) t := by cases e <;> exact ⟨hlu, hu.2⟩
      cases hd with
      | stop no => exact (no u hmem hit).elim
      | @step _ _ _ u' i' rest' _ q'' hu' hit' last' hi' tail' =>
        obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
        have hvl : v ≤ g l := hvk.trans (hg hlk)
        have hu'' : u' ∈ window e v t := by cases e <;> exact ⟨hvl.trans_lt hu'.1, hu'.2⟩
        obtain rfl := le_antisymm (last _ hu'' hit') (last' _ hmem hit)
        exact ⟨rest', y', q'', tail', hp', by rw [hK, List.length_cons]; omega, hS⟩
    have hmid : cellTerm g K S w m = 0 := by
      obtain ⟨d', y', q', -, -, hK, -⟩ := later (m+1) le_rfl hjk
      have hne : K m ≠ K (m+1) := by rw [(early m hbm le_rfl).1, hK]; omega
      simp [cellTerm, hne]
    have hsum : ∑ l ∈ Finset.Ico b k, cellTerm g K S w l =
        (w x (g b) - w x (g m)) + ∑ l ∈ Finset.Ico (m+1) k, cellTerm g K S w l := by
      rw [← Finset.sum_Ico_consecutive _ (hbm.trans m.le_succ) hjk,
        Finset.sum_Ico_succ_top hbm, hmid, add_zero, sum_still hbm early]
    have a0 := hq g K S (m+1) k (k₀+1) hg hjk (fun l => (hm l).trans d0) hvk
      (hkv.trans (by linarith)) ⟨hju, by
        have := hm m; have : (u : ℝ) ≤ g m := NNReal.coe_le_coe.mpr hum; linarith⟩ later
    have a1 := hr (g m) hum (by
      have := hm m; have : (g (m+1) : ℝ) < u := NNReal.coe_lt_coe.mpr hju; linarith)
    have a2 := hl (g b) (hb.mono d2)
    rw [hsum]
    have hz : (if i = 0 then (0 : ℝ) else 0) = 0 := by simp
    rw [hz]
    rw [abs_le] at *
    constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2]

end TetrominoDeposition.Mix
