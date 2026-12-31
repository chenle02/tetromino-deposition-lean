/-
Le Chen. Proof of D9 of plan (c), for L:mix-cut-radii: the path estimates around one origin
(s, z) give the connections and the lower bound for costs in a cylinder whose centre (u, y) is
within (r, w) of the origin. It is used twice, for the given field and for the field with
fresh clocks. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.CutRadiiTarget
public import TetrominoDeposition.Exchange.OptionsLinks
public import TetrominoDeposition.Exchange.OptionsFilledMax
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix

open Cell (AxisZ)
open Exchange
open Shells
open Shells.Count (Link)
open Shells.Variables (BoundedPaths Connections)

variable {X₀ X : AxisZ} {v r w b T K A gap L L' δ η δ' η' C D B B' s u : ℝ} {z y : ℤ}
  {p : Bool → History} {a c : Layer} {i k : ℤ}

/-- A connection near the origin (s, z). -/
theorem link_near (hs : SeenFrom s z X₀ X) (hB : BoundedPaths X₀ none v r w b T K A L δ η)
    (hC : Connections X₀ none v r w b T K gap L' δ' η') (hA : L' ≤ A) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (h1 : L ≤ C) (h2 : L' ≤ C) (ha : IsLayer none a) (hc : IsLayer none c)
    (ta : |time a - s| ≤ T*r) (tc : |time c - s| ≤ T*r) (hg : gap*r ≤ time c - time a)
    (hi : |(i:ℝ)-z| ≤ K*w) (hk : |(k:ℝ)-z| ≤ K*w) : Link v b w C z X a c i k := by
  have ht (d : Layer) : time (moveLayer (-s) d) = time d - s := (sub_eq_add_neg _ _).symm
  have hl := link_of_paths (C := C) hB hC (a := moveLayer (-s) a) (c := moveLayer (-s) c)
    (i := i-z) (k := k-z)
    ⟨moveLayer_isLayer ha,moveLayer_isLayer hc,by change |time _| ≤ _; rwa [ht],
      by change |time _| ≤ _; rwa [ht],by rw [ht,ht]; linarith,
      by change |((i-z : ℤ):ℝ)| ≤ _; push_cast; exact hi,
      by change |((k-z : ℤ):ℝ)| ≤ _; push_cast; exact hk⟩ hA hb hw h1 h2
  have := link_carry hs hl
  rwa [moveLayer_neg',moveLayer_neg',sub_add_cancel,sub_add_cancel] at this

/-- The window of a connection may have its centre at y instead of z. -/
lemma link_centre (h : Link v b w C z X a c i k) (hy : |(y:ℝ)-z| ≤ w) (hb : 0 ≤ b)
    (hB : C + 1 ≤ B') : 0 ≤ w → Link v b w B' y X a c i k := by
  intro hw
  obtain ⟨q,hq,hq',hc⟩ := h
  refine ⟨q,hq,fun d hd => ?_,hc.trans (mul_le_mul_of_nonneg_right (by linarith) hb)⟩
  have h1 : |(q.site d:ℝ)-z| ≤ C*w := hq' d hd
  have h2 := abs_sub_le (q.site d:ℝ) z y
  rw [abs_sub_comm (z:ℝ) y] at h2
  have h3 := mul_le_mul_of_nonneg_right hB hw
  change |(q.site d:ℝ)-y| ≤ B'*w
  linarith

/-- No path that starts near the origin gains more than L b, wherever it goes. -/
theorem cost_near (hs : SeenFrom s z X₀ X) (hB : BoundedPaths X₀ none v r w b T K A L δ η)
    (ta : |time a - s| ≤ T*r) (tc : |time c - s| ≤ T*r) {q : History}
    (hq : q.Across X none a c) (hi : |(q.start:ℝ)-z| ≤ K*w) : -(L*b) ≤ q.cost v := by
  have hq' := carry_across hs.back hq
  have ht (d : Layer) : time (moveLayer (-s) d) = time d - s := (sub_eq_add_neg _ _).symm
  have hj := (hB _ hq'.1
    (by rw [hq'.2.1]; change |time _| ≤ _; rwa [ht])
    (by rw [hq'.2.2]; change |time _| ≤ _; rwa [ht])
    (.inl (by
      change |((q.start - - -z : ℤ):ℝ)| ≤ K*w
      push_cast; simpa using hi))).1
  unfold History.cost at hj ⊢
  rwa [carry_reward,carry_duration] at hj

/-- A successful outcome from the path estimates of one field around the origin (s, z). The two
prescribed positions of the witnesses are within B w of z. -/
theorem refilled_of_paths (hs : SeenFrom s z X₀ X)
    (hB : BoundedPaths X₀ none v r w b T K A L δ η)
    (hC : Connections X₀ none v r w b T K gap L' δ' η') (hT : 16 ≤ T) (hgap : gap ≤ 3)
    (hA : L' ≤ A) (hr : 0 < r) (hw : 1 ≤ w) (hb : 0 ≤ b) (hK : D + 2 ≤ K) (hK' : B ≤ K)
    (h1 : L + 1 ≤ B') (h2 : L' + 1 ≤ B') (hu : |u - s| ≤ r) (hy : |(y:ℝ)-z| ≤ w)
    (hp : ∀ j, |((p j).site (entryLayer u r):ℝ)-z| ≤ B*w ∧
      |((p j).site (leaveLayer u r):ℝ)-z| ≤ B*w) : Refilled v r w b D B' u y p X := by
  have hw0 : 0 ≤ w := by linarith
  obtain ⟨u1,u2⟩ := abs_le.mp hu
  have hTr : 16*r ≤ T*r := mul_le_mul_of_nonneg_right hT hr.le
  have hgr : gap*r ≤ 3*r := mul_le_mul_of_nonneg_right hgap hr.le
  have hKw := mul_le_mul_of_nonneg_right hK hw0
  have hKw' := mul_le_mul_of_nonneg_right hK' hw0
  have t1 : time (entryLayer u r) = u-15*r := rfl
  have t2 : time (leaveLayer u r) = u+9*r := rfl
  have near {c : Layer} {x : ℤ} (h : NearCylinder r w D u y c x) :
      u-6*r ≤ time c ∧ time c ≤ u+6*r ∧ |(x:ℝ)-z| ≤ K*w := by
    obtain ⟨k1,k2⟩ := abs_le.mp h.2.1
    have := abs_sub_le (x:ℝ) y z
    exact ⟨by linarith,by linarith,by linarith [h.2.2]⟩
  have hfit : max L L' + 1 ≤ B' := by
    rcases max_cases L L' with h | h <;> linarith [h.1]
  constructor
  · intro j c x hx
    obtain ⟨c1,c2,hxz⟩ := near hx
    have tc : |time c - s| ≤ T*r := abs_le.mpr ⟨by linarith,by linarith⟩
    exact ⟨link_centre (link_near hs hB hC hA hb hw0 (le_max_left _ _) (le_max_right _ _)
        (.inl rfl) hx.1 (by rw [t1]; exact abs_le.mpr ⟨by linarith,by linarith⟩) tc
        (by rw [t1]; linarith) ((hp j).1.trans hKw') hxz) hy hb hfit hw0,
      link_centre (link_near hs hB hC hA hb hw0 (le_max_left _ _) (le_max_right _ _)
        hx.1 (.inr (.inl rfl)) tc (by rw [t2]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
        (by rw [t2]; linarith) hxz ((hp j).2.trans hKw')) hy hb hfit hw0⟩
  · have pres {c : Layer} {x : ℤ} (h : Prescribed r w D u y p c x) :
        |time c - s| ≤ T*r ∧ |(x:ℝ)-z| ≤ K*w := by
      rcases h with h | ⟨j,h | h,rfl⟩
      · obtain ⟨c1,c2,hxz⟩ := near h
        exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hxz⟩
      · rw [h,t1]
        exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,(hp j).1.trans hKw'⟩
      · rw [h,t2]
        exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,(hp j).2.trans hKw'⟩
    intro a c x x' _ ha hc q hq
    have h := cost_near hs hB (pres ha).1 (pres hc).1 hq.1 (hq.2.1.symm ▸ (pres ha).2)
    have := mul_le_mul_of_nonneg_right (by linarith : L ≤ B') hb
    linarith

end TetrominoDeposition.Mix
