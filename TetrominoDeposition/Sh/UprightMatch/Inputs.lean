/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchInputs.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Rebuilt
public import TetrominoDeposition.Sh.UprightMatch.Range
public import TetrominoDeposition.Shells.Interior.CertFinite

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables

variable {S : Scales} {r D₀ ξ ξ' w τ R : ℝ} {s t : System}

/-- An ordinary path of slack at most B that passes the cut within K W stays within D₀ W up to
the time distance 8r. This is the long form of test 1. -/
theorem range_near {v K L δ η D₁ : ℝ} (h : Original S r D₀ ξ ξ' w τ R s) (hr : 0 < r)
    (hP : Swaps.LongPaths s.axis none v r (S.W r) (S.B r) 8 K L δ η R) (hW : 0 ≤ S.W r)
    (hL : L ≤ D₁) {J : Bool} {u : History} {g : ℝ} {a : Layer} (hu : s.Runs none J u g)
    (hs : (Windows.best s J) - S.B r ≤ g + (pay u)) (ha : u.On none a) (ht : |time a| ≤ r)
    (hx : |(u.site a:ℝ)| ≤ K*S.W r) (d : Layer) (hd : u.On none d) (hd' : |time d| ≤ 8*r) :
    |(u.site d:ℝ)| ≤ D₁*S.W r := by
  obtain ⟨r1,r2,r3⟩ := h.room
  have hor := h.good.time.2
  have e : s.rest = s.hor - s.cut.1 := rfl
  exact ((long_control h.good hu hs hu (by linarith) r3 h.sites hP
    ⟨a,ha,(ht.trans (by linarith) : |time a| ≤ 8*r),hx⟩).1 d hd hd').trans
      (mul_le_mul_of_nonneg_right hL hW)

/-- The additions lie in the strips, so beside the filled region, at hr ≤ |x| ≤ 7r/16, the
changed clocks are still those of the original. -/
theorem same_region {X : AxisZ} {Q : Set (ℝ × Tag)} {h R' : ℝ} (hr : 0 < r)
    (hh : 0 ≤ h)
    (hQ : ∀ x z, Launch t.axis x z ↔ Launch X x z ∨ (x,z) ∈ Q)
    (hin : ∀ q ∈ Q, ∃ i, q.1 ∈ strips r i)
    (hreg : ∀ y (j : ℤ) b, h*r ≤ |y| → |y| ≤ r/2 → |(j:ℝ)| < R' →
      (Launch X y (j,b) ↔ Launch s.axis y (j,b))) :
    SameRegion s t (-(7/16*r)) (-(h*r)) R' ∧ SameRegion s t (h*r) (7/16*r) R' := by
  have key : ∀ x (i : ℤ) e, h*r ≤ |x| → |x| ≤ 7/16*r → |(i:ℝ)| < R' →
      (Launch s.axis x (i,e) ↔ Launch t.axis x (i,e)) := by
    intro x i e h1 h2 hi
    rw [hQ,hreg x i e h1 (by linarith) hi,or_iff_left]
    intro hq
    obtain ⟨j,j0,j1⟩ := hin _ hq
    obtain ⟨x0,x1⟩ := abs_le.mp h2
    fin_cases j <;> simp [stripStart,stripSpan] at j0 j1 <;> linarith
  have h0 := mul_nonneg hh hr.le
  refine ⟨fun x i e h1 h2 hi => key x i e ?_ ?_ hi,fun x i e h1 h2 hi => key x i e ?_ ?_ hi⟩
  · exact le_abs.mpr (.inr (by linarith))
  · exact abs_le.mpr ⟨h1,by linarith⟩
  · exact h1.trans (le_abs_self x)
  · exact abs_le.mpr ⟨by linarith,h2.le⟩

/-- The marks of the book: a finite set in the box off which the changed clocks and those of the
exterior original agree. It holds the additions and every launch of the two in the filled box. -/
theorem marks {X : AxisZ} {Q : Set (ℝ × Tag)} {D K : ℝ} (hr : 0 ≤ r) (hQf : Q.Finite)
    (hQ : ∀ x z, Launch t.axis x z ↔ Launch X x z ∨ (x,z) ∈ Q) (hX : RegularAxis X)
    (hs : RegularAxis s.axis)
    (hXs : ∀ x (z : Tag), ¬ (|x| ≤ r ∧ |(z.1:ℝ)| ≤ D*S.W r) →
      (Launch X x z ↔ Launch s.axis x z))
    (hq : ∀ q ∈ Q, |q.1| ≤ 2*r ∧ |(q.2.1:ℝ)| ≤ D*S.W r) (hK : D*S.W r + 2 ≤ K*S.W r) :
    ∃ M : Set (ℝ × Tag), M.Finite ∧ Q ⊆ M ∧
      (∀ x z, (x,z) ∉ M → (Launch t.axis x z ↔ Launch s.axis x z)) ∧
      ∀ q ∈ M, |q.1| ≤ 2*r ∧ |(q.2.1:ℝ)| + 2 ≤ K*S.W r := by
  let I : Set Tag := {z | |(z.1:ℝ)| ≤ D*S.W r}
  let F (Y : AxisZ) (z : Tag) : Set (ℝ × Tag) := (·,z) '' {x ∈ Icc (-r) r | Launch Y x z}
  have hI : I.Finite := by
    refine ((finite_Icc (-⌈D*S.W r⌉) ⌈D*S.W r⌉).prod finite_univ).subset fun z hz => ?_
    obtain ⟨h1,h2⟩ := abs_le.mp (show |(z.1:ℝ)| ≤ D*S.W r from hz)
    have h3 := Int.le_ceil (D*S.W r)
    refine ⟨⟨?_,?_⟩,mem_univ _⟩
    · exact_mod_cast (by push_cast; linarith : ((-⌈D*S.W r⌉ : ℤ):ℝ) ≤ z.1)
    · exact_mod_cast h2.trans h3
  have hF {Y : AxisZ} (hY : RegularAxis Y) (z : Tag) : (F Y z).Finite :=
    (Interior.cert_launch_finite hY z).image _
  refine ⟨Q ∪ ⋃ z ∈ I, F X z ∪ F s.axis z,
    hQf.union (hI.biUnion fun z _ => (hF hX z).union (hF hs z)),subset_union_left,
    fun x z hn => ?_,fun q h => ?_⟩
  · rw [mem_union,not_or] at hn
    rw [hQ,or_iff_left hn.1]
    by_cases hb : |x| ≤ r ∧ |(z.1:ℝ)| ≤ D*S.W r
    · have key {Y : AxisZ} (hY : F Y z ⊆ F X z ∪ F s.axis z) : ¬ Launch Y x z := fun hl =>
        hn.2 (mem_iUnion₂.mpr ⟨z,hb.2,hY ⟨x,⟨abs_le.mp hb.1,hl⟩,rfl⟩⟩)
      exact iff_of_false (key subset_union_left) (key subset_union_right)
    · exact hXs x z hb
  · rcases h with h | h
    · exact ⟨(hq q h).1,by linarith [(hq q h).2]⟩
    · obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp h
      have hz' : |(z.1:ℝ)| ≤ D*S.W r := hz
      rcases h with ⟨x,⟨hx,-⟩,rfl⟩ | ⟨x,⟨hx,-⟩,rfl⟩ <;>
      exact ⟨(abs_le.mpr hx).trans (by linarith),by change |(z.1:ℝ)|+2 ≤ _; linarith⟩

/-- The same witnesses at another triple of test 1, of a radius at least as large. So the lines,
which are found at a small radius, serve the rebuilding at a large one, and one choice of
witnesses serves both tolerances of `ArraysAgree`. -/
theorem Outside.at_triple {v K L δ η K' L' δ' η' : ℝ} {q : Bool → History} {c : Bool → ℝ}
    (h : Outside S v r D₀ ξ ξ' w τ R K L δ η s q c) (hK : K ≤ K')
    (hC : Swaps.Connections s.axis none v r (S.W r) (S.B r) 8 K' (1/16) L' δ' η')
    (hP : Swaps.LongPaths s.axis none v r (S.W r) (S.B r) 8 K' L' δ' η' R)
    (hδ : 0 ≤ δ') (hδ' : δ' ≤ 1/4) (hK' : K' ≤ D₀) (hL' : L' ≤ D₀) :
    Outside S v r D₀ ξ ξ' w τ R K' L' δ' η' s q c where
  orig := h.orig
  wit := { h.wit with
    range := fun J d hd ht => (h.wit.range J d hd ht).trans
      (mul_le_mul_of_nonneg_right hK h.pos.2.1) }
  conn := hC
  long := hP
  pos := ⟨h.pos.1,h.pos.2.1,h.pos.2.2.1,hδ,hδ'⟩
  small := h.small
  radii := ⟨hK',hL'⟩

end TetrominoDeposition.Sh.Upright.MatchPort
