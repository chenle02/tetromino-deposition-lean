/-
Le Chen. The restricted maximum is read from the local data of its window. Book, Chapter 17
(sites far apart read disjoint clocks).
-/
module

public import TetrominoDeposition.Ring.Restriction.Target
public import TetrominoDeposition.Ring.ConfinedLaw.ReadSteps
public import TetrominoDeposition.Ring.ConfinedLaw.Relabel
public import TetrominoDeposition.Ring.Confined.Closure

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ring.Restriction

open Graphical Lift Confined

/-- The window of lifts within r of x, as an integer interval. -/
lemma mem_window (x z : ℤ) (r : ℝ) :
    z ∈ Icc ⌈(x:ℝ) - r⌉ ⌊(x:ℝ) + r⌋ ↔ |(z:ℝ) - x| ≤ r := by
  rw [mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- A window shorter than L projects injectively to the ring. -/
lemma window_inj {L : ℕ} (x : ℤ) {r : ℝ} (hr : 2*r < L) :
    InjOn (fun z : ℤ => (z : ZMod L)) (Icc ⌈(x:ℝ) - r⌉ ⌊(x:ℝ) + r⌋) := by
  intro y hy z hz hyz
  rw [mem_window] at hy hz
  have hd : (L:ℤ) ∣ y - z := (ZMod.intCast_eq_intCast_iff_dvd_sub z y L).mp hyz.symm
  have hlt : |((y - z : ℤ) : ℝ)| < L := by
    push_cast
    calc |(y:ℝ) - z| = |((y:ℝ) - x) - ((z:ℝ) - x)| := by ring_nf
      _ ≤ |(y:ℝ) - x| + |(z:ℝ) - x| := abs_sub _ _
      _ < L := by linarith
  have hlt' : |y - z| < (L:ℤ) := by exact_mod_cast hlt
  have := Int.eq_zero_of_abs_lt_dvd hd hlt'
  omega

/-- Rewards readable from the local data D: some steps cs from x to an end
lift y, all visited lifts in J, read inside (s,t]. -/
def readable (J : Set ℤ) (s t : Time) (x : ℤ) (D : Data) : Set ℤ :=
  {k | ∃ (y : ℤ) (cs : List ℤ), seen x (visits x cs) ⊆ J ∧ readSteps D s t y cs x (Ioc s t) k}

/-- The reader: the largest readable reward (0 if there is none or no largest). -/
def reader (J : Set ℤ) (s t : Time) (x : ℤ) (D : Data) : ℤ := sSup (readable J s t x D)

lemma readable_meas (J : Set ℤ) (s t : Time) (x k : ℤ) :
    MeasurableSet {D : Data | k ∈ readable J s t x D} :=
  test_exists fun y => test_exists fun cs => (test_const _).inter
    (readSteps_meas cs (readable.initial s t) x y k)

private lemma sSup_int_eq (S : Set ℤ) (k : ℤ) :
    sSup S = k ↔ (k ∈ S ∧ ∀ k' ∈ S, k' ≤ k) ∨
      (k = 0 ∧ ((∀ k', k' ∉ S) ∨ ∀ n : ℤ, ∃ k' ∈ S, n < k')) := by
  constructor
  · intro h
    by_cases hb : BddAbove S
    · by_cases hn : S.Nonempty
      · left
        rw [← h]
        exact ⟨Int.csSup_mem hn hb,fun k' hk' => le_csSup hb hk'⟩
      · right
        rw [Set.not_nonempty_iff_eq_empty] at hn
        subst hn
        exact ⟨by rw [← h, Int.csSup_empty],Or.inl fun _ h => h⟩
    · right
      refine ⟨by rw [← h, Int.csSup_of_not_bddAbove hb],Or.inr fun n => ?_⟩
      by_contra hc
      push Not at hc
      exact hb ⟨n,hc⟩
  · rintro (⟨hk,hmax⟩|⟨rfl,hS|hS⟩)
    · exact IsGreatest.csSup_eq ⟨hk,hmax⟩
    · rw [show S = ∅ from eq_empty_iff_forall_notMem.mpr hS, Int.csSup_empty]
    · refine Int.csSup_of_not_bddAbove fun ⟨n,hn⟩ => ?_
      obtain ⟨k',hk',hlt⟩ := hS n
      exact absurd (hn hk') (not_le.mpr hlt)

lemma reader_meas (J : Set ℤ) (s t : Time) (x : ℤ) : Measurable (reader J s t x) := by
  refine measurable_to_countable' fun k => ?_
  have e : reader J s t x ⁻¹' {k} = {D | (k ∈ readable J s t x D ∧
      ∀ k', k' ∈ readable J s t x D → k' ≤ k) ∨ (k = 0 ∧ ((∀ k', k' ∉ readable J s t x D) ∨
        ∀ n : ℤ, ∃ k', k' ∈ readable J s t x D ∧ n < k'))} := by
    ext D
    simp only [mem_preimage, mem_singleton_iff, reader, mem_ofPred_eq]
    rw [sSup_int_eq]
  rw [e]
  have m := readable_meas J s t x
  exact ((m k).inter (test_forall fun k' => test_imp (m k') (test_const (k' ≤ k)))).union
    ((test_const (k = 0)).inter ((test_forall fun k' => (m k').compl).union
      (test_forall fun n : ℤ => test_exists fun k' => (m k').inter (test_const (n < k')))))

/-- On a regular record and an injectively projected window J = [a,d], the rewards of confined
ring paths are exactly the readable rewards of the local data. The relabelled clocks agree
with the ring clocks on J. -/
lemma weights_eq {L : ℕ} [NeZero L] (hL : 3 ≤ L) {t u : Time} (htu : t ≤ u) (x : ℤ) {r : ℝ}
    (hinj : InjOn (fun z : ℤ => (z : ZMod L)) (Icc ⌈(x:ℝ) - r⌉ ⌊(x:ℝ) + r⌋))
    (m : Counts) (b : Cell.Bits) (hm : regular m) :
    weights ((word L m b u).drop (total (sites L m) t)) x r =
      readable (Icc ⌈(x:ℝ) - r⌉ ⌊(x:ℝ) + r⌋) t u x
        (localData (Icc ⌈(x:ℝ) - r⌉ ⌊(x:ℝ) + r⌋) t u (rep L) m b) := by
  set J := Icc ⌈(x:ℝ) - r⌉ ⌊(x:ℝ) + r⌋ with hJ
  obtain ⟨σ,hσ⟩ := rep_permutation hinj
  have hn := reCounts_regular σ hm
  have same : ∀ z ∈ J, SameSite L m b (reCounts σ m) (reBits σ b) z := by
    intro z hz
    simp only [SameSite,reCounts,reBits,Function.comp_apply,hσ z hz,and_self,implies_true]
  have htr := confinedTransfer L hL m (reCounts σ m) b (reBits σ b) hm hn _ _ hinj same t u htu
  rw [localData_relabel hσ t u m b]
  ext k
  constructor
  · rintro ⟨y,V,⟨zs,hw,rfl⟩,hV⟩
    have hsub : seen x zs ⊆ J := fun z hz => (mem_window x z r).mpr (hV z hz)
    obtain ⟨cs,hr,he⟩ := (htr x y k _ hsub).1.mpr ⟨zs,hw,rfl⟩
    refine ⟨y,cs,he ▸ hsub,?_⟩
    exact (readSteps_iff hn (Subset.refl _) (he ▸ hsub)).mpr hr
  · rintro ⟨y,cs,hv,hr⟩
    have hroute := (readSteps_iff hn (Subset.refl _) hv).mp hr
    obtain ⟨zs,hw,he⟩ := (htr x y k _ hv).1.mp ⟨cs,hroute,rfl⟩
    exact ⟨y,_,⟨zs,hw,he⟩,fun z hz => (mem_window x z r).mp (hv hz)⟩

end TetrominoDeposition.Ring.Restriction
