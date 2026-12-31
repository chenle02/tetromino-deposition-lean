/-
Le Chen. The decreases of the tilted maximum when one interval of a film is renewed.
Deterministic. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Tilted.Blocks
public import TetrominoDeposition.Shells.Tilted.Renew
public import TetrominoDeposition.Shells.Tilted.Optimizer

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Tilted

open Cell (AxisZ RecordZ)
open Cell.Chord
open Graphical (Counts Time good)
open Variables (Scales)
open Diameter PassageAgreement TetrominoDeposition.Shells.Dual

variable {S : Scales} {v : ℝ → ℝ}

/-- The axis read by a film, with any first half. -/
abbrev filmAxis (u : RecordZ) (f : Film) : AxisZ := axis (frames f) (flags f) u

lemma film_greatest {f : Film} (hf : good (frames f)) (u : RecordZ) (v : ℝ → ℝ) (t : Time)
    (h : ℝ) :
    IsGreatest ((fun q : History => h*q.displacement-q.cost (v 0)) '' {q | FromZero t (filmAxis u f) q})
      (excess frames flags v h t f) := by
  have hg := score_greatest hf (flags f) u t h
  have he : ∀ q : History, FromZero t (filmAxis u f) q →
      h*q.displacement-q.cost (v 0) = h*q.displacement+q.reward-(t:ℝ)*v 0 := fun q hq => by
    rw [cost_panel hq.1]
    ring
  constructor
  · obtain ⟨q,hq,hs⟩ := hg.1
    exact ⟨q,hq,(he q hq).trans (congrArg (· - (t:ℝ)*v 0) hs)⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (he q hq).trans_le (sub_le_sub_right (hg.2 ⟨q,hq,rfl⟩) _)

lemma BlockGood.widen {c C q₁ L Y a t E : ℝ} {X : AxisZ} (h : BlockGood S v c C q₁ L Y X a t)
    (hE : C*S.B t*Y ≤ E) : CostBelow v c q₁ L X a t E ∧ CostAbove v C q₁ L X a t E := by
  refine ⟨fun s hs hx hd => ?_,fun x y hx hd => ?_⟩
  · have := h.1 s hs hx hd
    linarith
  · obtain ⟨p,p₁,p₂,p₃,p₄⟩ := h.2 x y hx hd
    exact ⟨p,p₁,p₂,p₃,by linarith⟩

theorem renewal_squares (hst : Standing S v) {c₀ C q₁ : ℝ} (hc₀ : 0 < c₀) (hC : 0 < C)
    (hq₁ : 0 < q₁) :
    ∃ q₀ θ A : ℝ, 0 < q₀ ∧ 0 < θ ∧ 0 < A ∧
      ∀ (m : ℕ) (r : Time) (f g : Film) (u : RecordZ) (κ Y L T : ℝ), 0 < m → 0 < r → 0 ≤ Y → 0 ≤ T →
        L ≤ q₀*r → good (frames f) → (∀ i < m, good (frames (renew (i*r) r f g))) →
        Cutting (filmAxis u f) → (∀ i < m, Cutting (filmAxis u (renew (i*r) r f g))) →
        (∀ q, Optimizer v κ (m*r) (filmAxis u f) q →
          ∑ k ∈ Finset.range m, |pieceMove q (-(m*r)) r k| ≤ L ∧ q.cost (v 0) ≤ T) →
        AllBlocks S v c₀ C q₁ L Y (filmAxis u f) (-(m*r)) r m →
        (∀ i < m, AllBlocks S v c₀ C q₁ L Y (filmAxis u (renew (i*r) r f g)) (-(m*r)) r m) →
        ∑ i ∈ Finset.range m, max 0 (excess frames flags v κ (m*r) f-
            excess frames flags v κ (m*r) (renew (i*r) r f g))^2 ≤
          A*(((m:ℝ)^(-θ)*T+C*S.B (m*r)*Y)*(T+m*(C*S.B r*Y))+m*(C*S.B r*Y)^2) := by
  obtain ⟨q₀,G,θ,A,hq₀,-,-,hθ,hA,h⟩ := decreases hst hc₀ hC hq₁
  refine ⟨q₀,θ,A,hq₀,hθ,hA,?_⟩
  intro m r f g u κ Y L T hm hr hY hT hL hf hren hX hXi hpath hall halli
  have hr₀ : (0:ℝ) < r := hr
  have hB := hst.physical.pos r hr₀
  have ht : (((m:Time)*r:Time):ℝ) = m*r := by push_cast; rfl
  obtain ⟨q,hq,hqv⟩ := (film_greatest hf u v (m*r) κ).1
  change κ*q.displacement-q.cost (v 0) = _ at hqv
  have hopt : ∀ q', FromZero ((m:ℝ)*r) (filmAxis u f) q' →
      κ*q'.displacement-q'.cost (v 0) ≤ κ*q.displacement-q.cost (v 0) := fun q' hq' => by
    rw [hqv]
    exact (film_greatest hf u v (m*r) κ).2 ⟨q',by rw [← ht] at hq'; exact hq',rfl⟩
  have hq' : FromZero ((m:ℝ)*r) (filmAxis u f) q := by rw [← ht]; exact hq
  obtain ⟨hsum,hcost⟩ := hpath q ⟨hq',hopt⟩
  let j : ℕ → ℕ := fun i => m-1-i
  have hj : ∀ i < m, j i < m := fun i hi => by simp only [j]; omega
  have hjr : ∀ i < m, ((j i:ℕ):ℝ)*r+r = m*r-i*r := fun i hi => by
    have h₁ : ((j i:ℕ):ℝ)+1+i = m := by
      have : j i+1+i = m := by simp only [j]; omega
      exact_mod_cast this
    rw [← h₁]
    ring
  have hmono : ∀ n : ℕ, 0 < n → n ≤ m → C*S.B (n*r)*Y ≤ C*S.B (m*r)*Y := fun n hn hnm => by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h₁ : (n:ℝ)*r ≤ m*r := mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hr₀.le
    have h₂ : S.B (n*r) ≤ S.B (m*r) := hst.physical.mono (mem_Ioi.mpr (by positivity))
      (mem_Ioi.mpr ((by positivity : (0:ℝ) < n*r).trans_le h₁)) h₁
    gcongr
  have hone : (((1:ℕ):ℝ)*r) = r := by rw [Nat.cast_one,one_mul]
  have key := h (filmAxis u f) (fun i => filmAxis u (renew (j i*r) r f g)) m (-(m*r)) r
    (C*S.B (m*r)*Y) (C*S.B r*Y) T L κ q
    (fun i => excess frames flags v κ (m*r) f-excess frames flags v κ (m*r) (renew (j i*r) r f g))
    hX (fun i hi => hXi _ (hj i hi)) hr₀ (by positivity)
    (by have := hmono 1 one_pos hm; rwa [hone] at this) hT hL hq'.1 hq'.2
    (fun q' h₁ h₂ => hopt q' ⟨h₁,h₂⟩) hsum hcost
    (fun i n hn hin => (hall i n hn hin).widen (hmono n hn (by omega)))
    (fun i hi => by
      have h₁ := (hall i 1 one_pos hi).widen le_rfl
      have h₂ := (halli _ (hj i hi) i 1 one_pos hi).widen le_rfl
      rw [hone] at h₁ h₂
      exact ⟨h₁.1,h₂.2⟩)
    (fun i hi t h₁ h₂ ho z => by
      have hn := (hren _ (hj i hi)).1
      refine renew_launch hn hf.1 (by linarith) (fun k => ho ?_) z
      have h₃ := hjr i hi
      have h₄ : (((j i:Time)*r:Time):ℝ) = (j i:ℕ)*r := by push_cast; rfl
      rw [h₄] at k
      constructor <;> linarith [k.1,k.2])
    (fun i hi q' h₁ h₂ => by
      rw [hqv]
      have h₃ := (film_greatest (hren _ (hj i hi)) u v (m*r) κ).2
        ⟨q',by rw [← ht] at h₁; exact ⟨h₁,h₂⟩,rfl⟩
      exact sub_le_sub_left h₃ _)
  rw [← Finset.sum_range_reflect]
  exact key

end TetrominoDeposition.Shells.Tilted
