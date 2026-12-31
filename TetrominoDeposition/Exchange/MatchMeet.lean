/-
Le Chen. The meetings that `entry_shift` and `exit_shift` ask for. Complete a best
original arrival (or continuation) in the original clocks, and reconstruct the changed one.
Both are tame, so by test 3 they meet in the interval where the reconstruction is the changed
path itself. From there to the window both see the same clocks. Book, Chapter 16, "Exact
equality on the windows" in the proof of P:tt-match.
-/
module

public import TetrominoDeposition.Exchange.MatchShift
public import TetrominoDeposition.Exchange.MatchRange

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Shells Shells.Variables

variable {s t : System} {J : Bool} {V : Set ℤ} {p q P U : History}

/-- Two paths that coincide on [a,b] with tame paths of one class meet there. -/
theorem meet_on {ρ W B D₀ ξ ξ' w a b : ℝ} (hm : s.MeetsMany ρ W B D₀ ξ ξ' w)
    (hP : s.Tame J (ξ*B) (8*ρ) (D₀*W) P) (hU : s.Tame J (ξ*B) (8*ρ) (D₀*W) U)
    (ha : -(4*ρ) ≤ a) (hab : a + ρ/16 ≤ b) (hb : b ≤ 4*ρ)
    (p1 : p.first ≤ before a) (p2 : before b ≤ p.last)
    (q1 : q.first ≤ before a) (q2 : before b ≤ q.last)
    (hp : ∀ d ∈ Icc (before a) (before b), P.site d = p.site d)
    (hq : ∀ d ∈ Icc (before a) (before b), U.site d = q.site d) :
    ∃ d ∈ Icc (before a) (before b), p.MeetsAt q none d := by
  obtain ⟨d,h1,⟨m1,m2,m3⟩⟩ := (hm J P U).1 hP hU a b ha (by linarith) (by linarith)
  have d1 : before a ≤ d := Prod.Lex.le_iff.mpr (.inl h1.1)
  have d2 : d ≤ before b := Prod.Lex.le_iff.mpr (.inl h1.2)
  exact ⟨d,⟨d1,d2⟩,⟨m1.1,p1.trans d1,d2.trans p2⟩,⟨m1.1,q1.trans d1,d2.trans q2⟩,by
    rw [← hp d ⟨d1,d2⟩,← hq d ⟨d1,d2⟩]
    exact m3⟩

/-- The axes of s and t have the same clocks at times in [a,b) and |x| < R. -/
def SameRegion (s t : System) (a b R : ℝ) : Prop :=
  ∀ x (i : ℤ) e, a ≤ x → x < b → |(i:ℝ)| < R →
    (Launch s.axis x (i,e) ↔ Launch t.axis x (i,e))

lemma sees_region {a b R : ℝ} {c d : Layer} (h : SameRegion s t a b R)
    (hc : before a ≤ c) (hd : d ≤ before b)
    (hp : ∀ x, a ≤ x → x < b → |(p.site (before x):ℝ)| < R) :
    SeesSame s.axis t.axis p c d := fun x h1 h2 e => by
  have g1 := Windows.before_iff.mp (hc.trans h1)
  have g2 := Windows.after_before.mp (h2.trans hd)
  exact h x _ e g1 g2 (hp x g1 g2)

/-- A tame path has its range at the ordinary layers near the cut. -/
lemma tame_range {e T K x : ℝ} (hP : s.Tame J e T K P) (h1 : -s.cut.1 ≤ x) (h2 : x ≤ s.rest)
    (hx : |x| ≤ T) : |(P.site (before x):ℝ)| ≤ K := by
  obtain ⟨c,⟨⟨-,f,l⟩,-⟩,-,h⟩ := hP
  exact h _ ⟨before_layer _ _,by rw [f]; exact Windows.before_iff.mpr h1,by
    rw [l]; exact Windows.before_iff.mpr h2⟩ hx

/-- The entry arrays on the first window differ by one constant. P completes a best arrival
of s, and U is the reconstruction in s of a best arrival of t. -/
theorem entry_agree {ρ W B D₀ ξ ξ' w a b u R : ℝ} (hs : s.Admissible) (ht : t.Admissible)
    (hρ : 0 < ρ) (hm : s.MeetsMany ρ W B D₀ ξ ξ' w) (hu : 0 ≤ u) (us : u ≤ s.cut.1)
    (ut : u ≤ t.cut.1) (ha : -(4*ρ) ≤ a) (hab : a + ρ/16 ≤ b) (hb : b ≤ -u)
    (as : -s.cut.1 ≤ a) (at' : -t.cut.1 ≤ a) (hR : D₀*W < R)
    (hr : SameRegion s t a (-u) R) (hf : ∀ i ∈ V, s.arrival u J i ≠ ⊥)
    (hg : ∀ i ∈ V, t.arrival u J i ≠ ⊥)
    (hP : ∀ i ∈ V, ∀ c p, BestEntry s u J i c p → ∃ P, s.Tame J (ξ*B) (8*ρ) (D₀*W) P ∧
      ∀ d ∈ Icc (before a) (before (-u)), P.site d = p.site d)
    (hU : ∀ i ∈ V, ∀ c q, BestEntry t u J i c q →
      (∀ x, a ≤ x → x < -u → |(q.site (before x):ℝ)| < R) ∧
      ∃ U, s.Tame J (ξ*B) (8*ρ) (D₀*W) U ∧
        ∀ d ∈ Icc (before a) (before b), U.site d = q.site d) :
    ∃ x : ℝ, ∀ i ∈ V, t.arrival u J i = s.arrival u J i + (x : WithBot ℝ) := by
  refine entry_shift hs ht hu us ut hf hg fun i hi j hj c c' p q bp bq => ?_
  obtain ⟨P,tP,eP⟩ := hP i hi c p bp
  obtain ⟨rq,U,tU,eU⟩ := hU j hj c' q bq
  obtain ⟨-,⟨⟨-,pf,pl⟩,-,-⟩,-⟩ := bp
  obtain ⟨-,⟨⟨-,qf,ql⟩,-,-⟩,-⟩ := bq
  have bu := Windows.before_iff.mpr hb
  obtain ⟨d,⟨d1,-⟩,hd⟩ := meet_on hm tP tU ha hab (by linarith)
    (by rw [pf]; exact Windows.before_iff.mpr as) (by rw [pl]; exact bu)
    (by rw [qf]; exact Windows.before_iff.mpr at') (by rw [ql]; exact bu)
    (fun d hd => eP d ⟨hd.1,hd.2.trans bu⟩) eU
  refine ⟨d,hd,sees_region hr d1 pl.le fun x h1 h2 => ?_,sees_region hr d1 ql.le rq⟩
  rw [← eP _ ⟨Windows.before_iff.mpr h1,Windows.before_iff.mpr h2.le⟩]
  exact (tame_range tP (by linarith) (by linarith [sub_pos.mpr hs.time.2,
    show s.rest = s.hor-s.cut.1 from rfl]) (abs_le.mpr ⟨by linarith,by linarith⟩)).trans_lt hR

/-- The exit arrays on the second window differ by one constant. The completions are
taken in one class, for the paths of this class to meet. -/
theorem exit_agree {ρ W B D₀ ξ ξ' w a b u R : ℝ} (hs : s.Admissible) (ht : t.Admissible)
    (hρ : 0 < ρ) (hm : s.MeetsMany ρ W B D₀ ξ ξ' w) (hu : 0 ≤ u) (us : b ≤ s.rest)
    (ut : b ≤ t.rest) (hb : b ≤ 4*ρ) (hab : a + ρ/16 ≤ b) (ha : u ≤ a) (hR : D₀*W < R)
    (hr : SameRegion s t u b R) (hf : ∀ i ∈ V, s.exit u i ≠ ⊥) (hg : ∀ i ∈ V, t.exit u i ≠ ⊥)
    (hP : ∀ i ∈ V, ∀ p, BestExit s u i p → ∃ P, s.Tame J (ξ*B) (8*ρ) (D₀*W) P ∧
      ∀ d ∈ Icc (before u) (before b), P.site d = p.site d)
    (hU : ∀ i ∈ V, ∀ q, BestExit t u i q →
      (∀ x, u ≤ x → x < b → |(q.site (before x):ℝ)| < R) ∧
      ∃ U, s.Tame J (ξ*B) (8*ρ) (D₀*W) U ∧
        ∀ d ∈ Icc (before a) (before b), U.site d = q.site d) :
    ∃ x : ℝ, ∀ i ∈ V, t.exit u i = s.exit u i + (x : WithBot ℝ) := by
  have cs := hs.time.1
  have ct := ht.time.1
  refine exit_shift hs ht (by linarith) (by linarith) (by linarith) (by linarith) hf hg
    fun i hi j hj p q bp bq => ?_
  obtain ⟨P,tP,eP⟩ := hP i hi p bp
  obtain ⟨rq,U,tU,eU⟩ := hU j hj q bq
  obtain ⟨⟨⟨-,pf,pl⟩,-,-⟩,-⟩ := bp
  obtain ⟨⟨⟨-,qf,ql⟩,-,-⟩,-⟩ := bq
  have bu := Windows.before_iff.mpr ha
  obtain ⟨d,⟨-,d2⟩,hd⟩ := meet_on hm tP tU (by linarith) hab hb
    (by rw [pf]; exact bu) (by rw [pl]; exact Windows.before_iff.mpr us)
    (by rw [qf]; exact bu) (by rw [ql]; exact Windows.before_iff.mpr ut)
    (fun d hd => eP d ⟨bu.trans hd.1,hd.2⟩) eU
  refine ⟨d,hd,sees_region hr pf.ge d2 fun x h1 h2 => ?_,sees_region hr qf.ge d2 rq⟩
  rw [← eP _ ⟨Windows.before_iff.mpr h1,Windows.before_iff.mpr h2.le⟩]
  exact (tame_range tP (by linarith) (by linarith)
    (abs_le.mpr ⟨by linarith,by linarith⟩)).trans_lt hR

end TetrominoDeposition.Exchange.Match
