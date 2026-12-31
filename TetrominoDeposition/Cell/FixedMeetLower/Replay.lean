module

public import TetrominoDeposition.Cell.FixedMeetLower.Grid
public import TetrominoDeposition.Cell.CertificateClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell.MeetBound

open Graphical

abbrev Test (k : ℕ) := Certificate (fun _ : Index k => Bool)

def Used (s : Time) (S : Set Point) {k : ℕ} (i : Index k) :=
  ∃ t ∈ bin s i, ((index i).1,t) ∈ S

open scoped Classical in
def ask (s : Time) (k : ℕ) (S : Set Point) : Test k :=
  fun i => if Used s S i then some true else none

def Marginal (s : Time) (k : ℕ) (y : ℤ) (a : ℝ) : Set (Index k → Bool) :=
  {x | ∀ n b, good n → bits s k n b = x → a < Endgame.height n b s y 0}

variable {k : ℕ} {s : Time} {n : Counts} {b : Bits} {S U : Set Point} {y : ℤ} {a : ℝ}

lemma ask_iff (x : Index k → Bool) :
    Accepts true (ask s k S) x ↔ ∀ i, Used s S i → x i = true := by
  classical
  constructor
  · intro h i hi
    have hh : true ≤ x i := by simpa using h i true (by simp [ask,hi])
    exact le_antisymm (by cases x i <;> decide) hh
  · intro h i u hu
    by_cases hi : Used s S i
    · simp [h i hi]
    · simp [ask,hi] at hu

lemma accepts_record (hn : good n) (h : GoodRecord n b s y a S) :
    Accepts true (ask s k S) (bits s k n b) := by
  obtain ⟨x,q,hS,_⟩ := h
  apply (ask_iff _).mpr
  rintro i ⟨t,ht,hp⟩
  exact (bits_iff hn i).mpr ⟨t,ht,(hS.2.1 _ hp).2.1⟩

lemma replay (hn : good n) (hf : Fits s k S)
    (ha : Accepts true (ask s k S) (bits s k n b)) :
    ∃ f : Point → Time, (∀ p ∈ S, HasPoint n b p.1 (f p) ∧ f p ≤ s) ∧
      (∀ p ∈ S, ∀ r ∈ S, p.2 < r.2 → f p < f r) := by
  have he : ∀ p ∈ S, ∃ t, (HasPoint n b p.1 t ∧ t ≤ s) ∧
      t ≤ p.2 + mesh 0 s k ∧ p.2 ≤ t + mesh 0 s k := by
    intro p hp
    obtain ⟨i,hi,ht⟩ := hf.1 p hp
    have hu : Used s S i := ⟨p.2,ht,by rw [hi]; exact hp⟩
    obtain ⟨t,hb,hh⟩ := (bits_iff hn i).mp ((ask_iff _).mp ha i hu)
    rw [hi] at hh
    exact ⟨t,⟨hh,bin_le hb⟩,near ht hb,near hb ht⟩
  choose! f h using he
  refine ⟨f,fun p hp => (h p hp).1,?_⟩
  intro p hp r hr hpr
  have hlt := (hf.2 p hp r hr hpr).trans_le (h r hr).2.2
  exact (h p hp).2.1.trans_lt (lt_of_add_lt_add_right hlt)

lemma sufficient {N : Counts} {B : Bits} (h : GoodRecord N B s y a S) (hf : Fits s k S)
    {x : Index k → Bool} (ha : Accepts true (ask s k S) x) : x ∈ Marginal s k y a := by
  rintro n b hn rfl
  obtain ⟨f,ht,ho⟩ := replay hn hf ha
  obtain ⟨_,_,hr,hq,_⟩ := h
  exact hq.trans_le (hr.2.2 n b hn f s ht ho)

lemma separate_bits (hf : Fits s k (S ∪ U)) (hd : Disjoint S U)
    (i : Index k) (hs : Used s S i) (hu : Used s U i) : False := by
  obtain ⟨u,hu',h₁⟩ := hs
  obtain ⟨v,hv',h₂⟩ := hu
  rcases lt_trichotomy u v with h|rfl|h
  · have he := hf.2 _ (.inl h₁) _ (.inr h₂) h
    exact he.not_ge ((near hu' hv').trans (le_add_of_nonneg_right bot_le))
  · exact Set.disjoint_left.mp hd h₁ h₂
  · have he := hf.2 _ (.inr h₂) _ (.inl h₁) h
    exact he.not_ge ((near hv' hu').trans (le_add_of_nonneg_right bot_le))

end TetrominoDeposition.Cell.MeetBound
