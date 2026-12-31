/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorInteriorTarget
public import TetrominoDeposition.Sh.Anchor.Reader
public import TetrominoDeposition.Shells.Diameter.ReadPair

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

open Shells.Diameter
open scoped Topology

namespace Observe
variable {Q : Box} {n : Counts} {p q : History} {w : ℝ}

/-- A countable common observation of two histories. Include the
left boundary, even if it is a departure. See Shells/Diameter/ReadPair. -/
def look (n : Counts) (x : ℝ) (i : Diameter.Probe) :=
  probe (before x) (post 0) i (axis n)

def Trace (d : Data) (n : Counts) (t R : ℝ) (p q : History) (G : ℤ → ℤ → Prop) :=
  ∀ i, let c := look n (t-R-d.T) i
       |age d c-t| ≤ R → G (p.site c) (q.site c)

lemma time_order {a b : Layer} (h : a ≤ b) : time a ≤ time b :=
  Prod.Lex.monotone_fst _ _ h

lemma trace_iff {d : Data} {t R : ℝ} {G : ℤ → ℤ → Prop}
    (hn : good n) (hp : p.Valid (axis n) none) (hq : q.Valid (axis n) none) :
    Trace d n t R p q G ↔ ∀ c, band d t R c → G (p.site c) (q.site c) := by
  constructor
  · intro h c hc
    have hl : t-R-d.T ≤ time c := by
      have := (abs_le.mp hc.2).1
      unfold age at this
      linarith
    have ha : before (t-R-d.T) ≤ c := by
      rcases hl.eq_or_lt with h|h
      · exact Prod.Lex.le_iff.mpr (.inr ⟨h,Fin.zero_le _⟩)
      exact Prod.Lex.le_iff.mpr (.inl h)
    obtain ⟨i,_,hu,hv,he,hf⟩ := probe_pair (axis_regular hn.1) hp hq (.inl rfl) ha (post 0)
    rw [← he,← hf]
    apply h i
    have h₁ : t-R-d.T ≤ time (look n (t-R-d.T) i) := time_order hu
    have h₂ : time (look n (t-R-d.T) i) ≤ time c := time_order hv
    have h₃ := (abs_le.mp hc.2).2
    unfold age at h₃ ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro h i
    dsimp only
    intro hi
    exact h (look n (t-R-d.T) i) ⟨probe_isLayer (.inl rfl) (.inr (.inl rfl)) i (axis n),hi⟩

def Meet (d : Data) (n : Counts) (p q : History) (a b : ℝ) :=
  ∃ (r : ℚ) (i : Diameter.Probe), let c := look n r i
    age d c ∈ Ioo a b ∧ pre d.T ≤ c ∧ c ≤ post 0 ∧ p.site c = q.site c

lemma meet_iff {d : Data} {a b : ℝ} (ha₀ : 0 ≤ a) (hn : good n)
    (hp : path n (pre d.T) (post 0) p) (hq : path n (pre d.T) (post 0) q) :
    Meet d n p q a b ↔ ∃ c, p.MeetsAt q none c ∧ age d c ∈ Ioo a b := by
  constructor
  · rintro ⟨r,i,ht,ha,hb,he⟩
    have h : IsLayer none (look n r i) :=
      probe_isLayer (.inl rfl) (.inr (.inl rfl)) i (axis n)
    refine ⟨_,⟨⟨h,?_⟩,⟨h,?_⟩,he⟩,ht⟩
    · rw [hp.2.1,hp.2.2]
      exact ⟨ha,hb⟩
    · rw [hq.2.1,hq.2.2]
      exact ⟨ha,hb⟩
  · rintro ⟨c,⟨hc,_,he⟩,ht⟩
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show a-d.T < time c by
      have h := ht.1
      unfold age at h
      linarith)
    have ha : before r ≤ c := Prod.Lex.le_iff.mpr (.inl hr')
    obtain ⟨i,_,hu,hv,h₁,h₂⟩ := probe_pair (axis_regular hn.1) hp.1 hq.1 (.inl rfl) ha (post 0)
    have hm : (r:ℝ) ≤ time (look n r i) := time_order hu
    have hm' : time (look n r i) ≤ time c := time_order hv
    have hb : c ≤ post 0 := hc.2.2.trans_eq hp.2.2
    refine ⟨r,i,⟨?_,?_⟩,?_,hv.trans hb,h₁.trans (he.trans h₂.symm)⟩
    · change a < time (look n r i) + d.T
      linarith
    · change time (look n r i) + d.T < b
      have h := ht.2
      unfold age at h
      linarith
    · have hh : -(d.T:ℝ) < time (look n r i) := by linarith
      exact Prod.Lex.le_iff.mpr (.inl hh)

end Observe

end TetrominoDeposition.Sh.AnchorCylinder
