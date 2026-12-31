/-
Le Chen. The stored halves are the fields with unit jumps and no ties. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.ClockLaw.Field
public import TetrominoDeposition.Cell.FollowRestrict

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Fresh

open Cell (AxisZ RecordZ Tag Horizon stream)
open Graphical (Counts regular ring)

lemma Channel.jump_or {f : ℝ≥0 → ℤ} (hf : Channel f) {t : ℝ≥0} (ht : 0 < t) :
    (∀ s < t, f s < f t) ∧ (∀ᶠ s in 𝓝[<] t, f t = f s + 1) ∨
      (¬ ∀ s < t, f s < f t) ∧ ∀ᶠ s in 𝓝[<] t, f t = f s := by
  by_cases hj : ∀ s < t, f s < f t
  · refine .inl ⟨hj, ?_⟩
    filter_upwards [hf.left t ht, self_mem_nhdsWithin] with s h hs
    have := hj s hs
    omega
  · refine .inr ⟨hj, ?_⟩
    push Not at hj
    obtain ⟨c, hct, hc⟩ := hj
    filter_upwards [Ico_mem_nhdsLT hct] with s hs
    exact le_antisymm (hc.trans (hf.mono hs.1)) (hf.mono hs.2.le)

lemma regular_channel {n : Counts} (hn : regular n) (i : ℤ) : Channel fun t => (n i t : ℤ) := by
  obtain ⟨h0, hm, hc, -, hj⟩ := hn i
  refine ⟨by simp [h0], fun s t h => by exact_mod_cast hm h, fun t => ?_, fun t ht => ?_⟩
  · have := hc.isRightContinuous t
    rw [ContinuousWithinAt, nhds_discrete ℕ, tendsto_pure] at this
    filter_upwards [this] with s hs
    exact_mod_cast hs
  · have hl := hm.tendsto_leftLim t
    rw [nhds_discrete ℕ, tendsto_pure] at hl
    filter_upwards [hl] with s hs
    by_cases hr : ring n i t
    · have := (hj t hr).1
      omega
    · have h1 : ¬ leftLim (n i) t < n i t := fun h => hr ⟨ht, h⟩
      have h2 := hm.leftLim_le (le_refl t)
      omega

lemma regular_stream {n : Counts} (hn : regular n) (b : Cell.Bits) (e : Bool) :
    regular (stream e n b) := ((Cell.decomposition n hn b).2 e).1

theorem simple_of_half {z : RecordZ} (h : Half z) : Simple z := by
  have hr := h.ring
  obtain ⟨n, b, hn, rfl⟩ := h
  have key (p : Tag) (t : ℝ≥0) (hj : Jump (Cell.storeField (Cell.fieldOf n b)) p t) :
      ring n p.1 t ∧ b (p.1, leftLim (n p.1) t) = p.2 := by
    have h1 := (hr p t).mpr hj
    have h2 : ring (stream p.2 n b) p.1 t := by simpa [Cell.storeField, Cell.fieldOf] using h1
    exact (Cell.stream_ring hn b p.2).mp h2
  refine ⟨fun p => regular_channel (regular_stream hn b p.2) p.1, fun p q t hp hq => ?_,
    fun p T => ((hn p.1).2.2.2.1 T).subset fun t ht => ⟨ht.1, (key p t ht.2).1⟩⟩
  obtain ⟨h1, h2⟩ := key p t hp
  obtain ⟨h3, h4⟩ := key q t hq
  have hs : p.1 = q.1 := Cell.ring_distinct hn h1 h3
  exact Prod.ext hs (by rw [← h2, ← h4, hs])

theorem Simple.half {z : RecordZ} (h : Simple z) : Half z := by
  classical
  let n : Counts := fun i t => (z (i, true) t + z (i, false) t).toNat
  have pos (p : Tag) (t : ℝ≥0) : 0 ≤ z p t :=
    (h.channel p).zero ▸ (h.channel p).mono (zero_le (a := t))
  have hv (i : ℤ) (t : ℝ≥0) : (n i t : ℤ) = z (i, true) t + z (i, false) t :=
    Int.toNat_of_nonneg (add_nonneg (pos _ _) (pos _ _))
  have hc (i : ℤ) : Channel fun t => (n i t : ℤ) := by
    simp only [hv]
    have h1 := h.channel (i, true)
    have h2 := h.channel (i, false)
    refine ⟨by simp [h1.zero, h2.zero], h1.mono.add h2.mono, fun t => ?_, fun t ht => ?_⟩
    · filter_upwards [h1.right t, h2.right t] with s a b
      omega
    · rcases h1.jump_or ht with ⟨a, a'⟩ | ⟨-, a'⟩ <;> rcases h2.jump_or ht with ⟨b, b'⟩ | ⟨-, b'⟩
      · exact absurd (h.apart (i, true) (i, false) t ⟨ht, a⟩ ⟨ht, b⟩) (by simp)
      all_goals
        filter_upwards [a', b'] with s c d
        omega
  have hr (i : ℤ) (t : ℝ≥0) : ring n i t ↔ ∃ e, Jump z (i, e) t := by
    have hm : Monotone (n i) := fun s u hs => by exact_mod_cast (hc i).mono hs
    rw [ring_jump hm]
    constructor
    · rintro ⟨ht, hs⟩
      by_contra hne
      push Not at hne
      have q (e : Bool) : ∀ᶠ s in 𝓝[<] t, z (i, e) t = z (i, e) s :=
        ((h.channel (i, e)).jump_or ht).elim (fun a => absurd ⟨ht, a.1⟩ (hne e)) And.right
      have hb : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
      obtain ⟨s, ⟨a, b⟩, hst⟩ := (((q true).and (q false)).and self_mem_nhdsWithin).exists
      have h1 := hs s hst
      have h2 := hv i s
      have h3 := hv i t
      omega
    · rintro ⟨e, ht, hs⟩
      refine ⟨ht, fun s hst => ?_⟩
      have h1 := hs s hst
      have h2 := hv i s
      have h3 := hv i t
      have h4 := (h.channel (i, true)).mono hst.le
      have h5 := (h.channel (i, false)).mono hst.le
      cases e <;> omega
  have hn : regular n := by
    intro i
    have hm : Monotone (n i) := fun s u hs => by exact_mod_cast (hc i).mono hs
    refine ⟨by simpa using (hc i).zero, hm, (hc i).cadlag, fun T => ?_, fun t ht => ⟨?_, ?_⟩⟩
    · refine ((h.finite (i, true) T).union (h.finite (i, false) T)).subset ?_
      rintro t ⟨hT, hj⟩
      obtain ⟨e, he⟩ := (hr i t).mp hj
      cases e
      · exact .inr ⟨hT, he⟩
      · exact .inl ⟨hT, he⟩
    · rcases (hc i).leftLim ht.1 with a | a
      · exact a.2
      · exact absurd ((ring_jump hm t).mp ht).2 a.1
    · intro j hj
      have hm' : Monotone (n j) := fun s u hs => by exact_mod_cast (hc j).mono hs
      rcases (hc j).leftLim ht.1 with a | a
      · obtain ⟨e, he⟩ := (hr i t).mp ht
        obtain ⟨e', he'⟩ := (hr j t).mp ((ring_jump hm' t).mpr ⟨ht.1, a.1⟩)
        exact absurd (congrArg Prod.fst (h.apart _ _ t he' he)) hj
      · exact a.2
  let b : Cell.Bits := fun p => decide (∃ t, ring n p.1 t ∧ leftLim (n p.1) t = p.2 ∧
    Jump z (p.1, true) t)
  have hb (i : ℤ) (t : ℝ≥0) (ht : ring n i t) (e : Bool) :
      b (i, leftLim (n i) t) = e ↔ Jump z (i, e) t := by
    have hm := (hn i).2.1
    have hu (u : ℝ≥0) (hu : ring n i u) (hl : leftLim (n i) u = leftLim (n i) t) : u = t := by
      rcases lt_trichotomy u t with h1 | h1 | h1
      · have := hm.le_leftLim h1
        have := hu.2
        omega
      · exact h1
      · have := hm.le_leftLim h1
        have := ht.2
        omega
    have ht' : b (i, leftLim (n i) t) = true ↔ Jump z (i, true) t := by
      simp only [b, decide_eq_true_eq]
      exact ⟨fun ⟨u, h1, h2, h3⟩ => hu u h1 h2 ▸ h3, fun h3 => ⟨t, ht, rfl, h3⟩⟩
    cases e
    · rw [← Bool.not_eq_true, ht']
      obtain ⟨e, he⟩ := (hr i t).mp ht
      constructor
      · intro hno
        cases e
        · exact he
        · exact absurd he hno
      · intro h1 h2
        exact absurd (h.apart _ _ t h1 h2) (by simp)
    · exact ht'
  refine ⟨n, b, hn, funext fun p => ?_⟩
  refine (h.channel p).ext (regular_channel (regular_stream hn b p.2) p.1) fun t ht => ?_
  have hm := ((regular_stream hn b p.2) p.1).2.1
  have h1 := (ring_jump hm t).symm.trans (Cell.stream_ring hn b p.2)
  constructor
  · intro hs
    have hj : ring n p.1 t := (hr p.1 t).mpr ⟨p.2, ht, hs⟩
    exact fun s hst => Int.ofNat_lt.mpr ((h1.mpr ⟨hj, (hb _ t hj _).mpr ⟨ht, hs⟩⟩).2 s hst)
  · intro hs
    obtain ⟨h2, h3⟩ := h1.mp ⟨ht, fun s hst => Int.ofNat_lt.mp (hs s hst)⟩
    exact ((hb _ t h2 _).mp h3).2

end TetrominoDeposition.Shells.Fresh
