/-
Le Chen. Reading the cover events on the duplicated ring word, at every lift of the interval.
Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FourCover.Events
public import TetrominoDeposition.Ring.ConditionalLocal.WordExtend
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.FourCover

open Graphical Confined Box Lift

variable {L : ℕ} [NeZero L]

lemma word_length (L : ℕ) [NeZero L] (n : Counts) (m : Cell.Bits) (T : Time) :
    (word L n m T).length = total (sites L n) T := by
  simp [word]

lemma window_word {n : Counts} (hn : regular n) (m : Cell.Bits) {a b : Time} (hab : a ≤ b) :
    (doubled (word L n m b)).drop (doubled (word L n m a)).length =
      doubled ((word L n m b).drop (total (sites L n) a)) := by
  rw [Returns.drop_double (Returns.prefix_word L hn m a b hab),word_length]

lemma drop_cells (n : Counts) (m : Cell.Bits) (b : Time) (c : ℕ) :
    ∀ a ∈ (word L n m b).drop c, isCell a.2 :=
  fun a ha => word_cells L n m b a (List.mem_of_mem_drop ha)

/-- On a duplicated word, translating every lift by a multiple of L
preserves the reward and translates the visited set. -/
lemma trace_shift (hL : 3 ≤ L) {u : List (Letter L)} (hu : ∀ a ∈ u, isCell a.2) (k : ℤ)
    {x y q : ℤ} {V : Set ℤ} (h : traceRing (doubled u) x y q V) :
    traceRing (doubled u) (x + k*L) (y + k*L) q ((· + k*L) '' V) := by
  rw [trace_doubled hL u hu] at h ⊢
  obtain ⟨zs,hw,rfl⟩ := h
  refine ⟨zs.map (· + k*L),hw.shift_lift (k*L) (by simp),?_⟩
  ext l
  simp only [seen,mem_image,mem_ofPred_eq,List.mem_cons,List.mem_map]
  constructor
  · rintro ⟨l',(rfl|hl'),rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨l',hl',rfl⟩
  · rintro (rfl|⟨l',hl',rfl⟩)
    · exact ⟨x,Or.inl rfl,rfl⟩
    · exact ⟨l',Or.inr hl',rfl⟩

/-- On the event of one centre, both tests read the duplicated ring word. -/
lemma ring_readers (hL : 3 ≤ L) {n : Counts} (hn : regular n) (m : Cell.Bits) {z r : ℤ}
    (hinj : InjOn (fun y : ℤ => (y : ZMod L)) (Icc (z-r) (z+r))) {s t : Time} (hst : s ≤ t)
    {W h v d E : ℝ} (hv : 0 ≤ v)
    (hG : ringData L (Icc (z-r) (z+r)) s t (Cell.fieldOf n m) ∈
      shortTest (Icc (z-r) (z+r)) s t z W h ∩ boxTest (Icc (z-r) (z+r)) s t v d E) :
    (∀ (x y q : ℤ) (V : Set ℤ), |(x:ℝ) - z| ≤ W → V ⊆ Icc (z-r) (z+r) →
      traceRing (doubled ((word L n m t).drop (total (sites L n) s))) x y q V → (q:ℝ) ≤ h) ∧
    (∀ a b : Time, s ≤ a → a ≤ b → b ≤ t → ∀ (x y q : ℤ) (V : Set ℤ), V ⊆ Icc (z-r) (z+r) →
      traceRing (doubled ((word L n m b).drop (total (sites L n) a))) x y q V →
      bound v d E a b x y q) := by
  obtain ⟨σ,hσ⟩ := rep_permutation hinj
  have hn' := reCounts_regular σ hn
  have same : ∀ y ∈ Icc (z-r) (z+r), SameSite L n m (reCounts σ n) (reBits σ m) y := by
    intro y hy
    simp only [SameSite,reCounts,reBits,Function.comp_apply,hσ y hy,and_self,implies_true]
  rw [ringData_field,localData_relabel hσ s t n m] at hG
  obtain ⟨hs,hb⟩ := hG
  have hS := (shortTest_iff hst hn' _).mp hs
  have hB := (boxTest_iff _ hst hv hn' _).mp hb
  have htr (a b : Time) (hab : a ≤ b) (x y q : ℤ) (V : Set ℤ) (hV : V ⊆ Icc (z-r) (z+r)) :
      traceLine (reCounts σ n) (reBits σ m) a (Ioc a b) x y q V ↔
        traceRing (doubled ((word L n m b).drop (total (sites L n) a))) x y q V :=
    (confinedTransfer L hL n (reCounts σ n) m (reBits σ m) hn hn' (z-r) (z+r) hinj same
      a b hab x y q V hV).2
  refine ⟨fun x y q V hx hV hp => hS x y q V hx hV ((htr s t hst x y q V hV).mpr hp),
    fun a b ha hab hb x y q V hV hp => ?_⟩
  exact hB a b ha hab hb (Ioc a b) Ioo_subset_Ioc_self Ioc_subset_Icc_self
    (Ioc_subset_Ioc ha hb) x y q V hV
    ((segment_ordinary _ _ _ _ _ _ _ _).mpr ((htr a b hab x y q V hV).mpr hp))

/-- The same readers at every translate of the interval by a multiple of L. -/
lemma ring_readers_shift (hL : 3 ≤ L) {n : Counts} (hn : regular n) (m : Cell.Bits) {z r : ℤ}
    (hinj : InjOn (fun y : ℤ => (y : ZMod L)) (Icc (z-r) (z+r))) {s t : Time} (hst : s ≤ t)
    {W h v d E : ℝ} (hv : 0 ≤ v)
    (hG : ringData L (Icc (z-r) (z+r)) s t (Cell.fieldOf n m) ∈
      shortTest (Icc (z-r) (z+r)) s t z W h ∩ boxTest (Icc (z-r) (z+r)) s t v d E) (k : ℤ) :
    (∀ (x y q : ℤ) (V : Set ℤ), |((x - z - k*L : ℤ) : ℝ)| ≤ W →
      (∀ l ∈ V, z - r + k*L ≤ l ∧ l ≤ z + r + k*L) →
      traceRing (doubled ((word L n m t).drop (total (sites L n) s))) x y q V → (q:ℝ) ≤ h) ∧
    (∀ a b : Time, s ≤ a → a ≤ b → b ≤ t → ∀ (x y q : ℤ) (V : Set ℤ),
      (∀ l ∈ V, z - r + k*L ≤ l ∧ l ≤ z + r + k*L) →
      traceRing (doubled ((word L n m b).drop (total (sites L n) a))) x y q V →
      bound v d E a b x y q) := by
  obtain ⟨hS,hB⟩ := ring_readers hL hn m hinj hst hv hG
  have hsub {V : Set ℤ} (hV : ∀ l ∈ V, z - r + k*L ≤ l ∧ l ≤ z + r + k*L) :
      (· + -k*L) '' V ⊆ Icc (z-r) (z+r) := by
    rintro _ ⟨l,hl,rfl⟩
    obtain ⟨h1,h2⟩ := hV l hl
    constructor <;> linarith
  refine ⟨fun x y q V hx hV hp => ?_,fun a b ha hab hb x y q V hV hp => ?_⟩
  · refine hS _ _ q _ ?_ (hsub hV) (trace_shift hL (drop_cells n m t _) (-k) hp)
    have e : ((x + -k*L : ℤ) : ℝ) - z = ((x - z - k*L : ℤ) : ℝ) := by push_cast; ring
    rwa [e]
  · have hb' := hB a b ha hab hb _ _ q _ (hsub hV) (trace_shift hL (drop_cells n m b _) (-k) hp)
    have e : ((x + -k*L : ℤ) : ℝ) - ((y + -k*L : ℤ) : ℝ) = (x:ℝ) - y := by push_cast; ring
    unfold bound at hb' ⊢
    rwa [e] at hb'

end TetrominoDeposition.Ring.FourCover
