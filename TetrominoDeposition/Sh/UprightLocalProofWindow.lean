/-
Le Chen. T:sh-order, I10f. Box readers at arbitrary boundary faces. Book, Chapters 16 and
20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalProofRead
public import TetrominoDeposition.Sh.UprightLocalProofClip

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

variable {n : Counts} {J : Set ℤ} {a b : Layer} {e : Time} {t : ℝ} {p : History}

/-- On a closed panel the original axis and the clipped axis have
exactly the same launches at every retained site. -/
lemma clip_across (hn : regular n) (ht : 0 < t) (hab : panel e 1 t a b)
    (hc : p.Confined none J) :
    path (clip e (e + t.toNNReal) J n) a b p ↔ path n a b p := by
  have hl : ∀ r ∈ Icc (time a) (time b), ∀ z : Cell.Tag, z.1 ∈ J →
      (Launch (axis (clip e (e+t.toNNReal) J n)) r z ↔ Launch (axis n) r z) := by
    rintro r ⟨hr,hr'⟩ ⟨i,c⟩ hi
    rw [hab.2.1,one_mul] at hr
    rw [hab.2.2] at hr'
    let u := (-r).toNNReal
    have hu : (u:ℝ) = -r := Real.coe_toNNReal _ (by linarith [NNReal.coe_nonneg e])
    have h₁ : e ≤ u := NNReal.coe_le_coe.mp (by linarith)
    have h₂ : u ≤ e+t.toNNReal := by
      rw [← NNReal.coe_le_coe,NNReal.coe_add,Real.coe_toNNReal _ ht.le]
      linarith
    rw [show r = -(u:ℝ) by linarith,Anchor.launch_pre (clip_regular hn),
      Anchor.launch_pre hn,clip_ring hn]
    exact and_congr_left' (by simp only [show i ∈ J from hi,h₁,h₂,true_and])
  exact ⟨fun hp => Interior.cyl_persist hp hc hl,
    fun hp => Interior.cyl_persist hp hc (fun r hr z hz => (hl r hr z hz).symm)⟩

lemma confined (ht : 0 < t) (hab : panel e 1 t a b) (v h : ℝ) (I J : Set ℤ) :
    ReadsBox e t J (boxGain v h a b I J) ∧ ReadsBox e t J (boxLoss v h a b I J) ∧
      ∀ n, boxLoss v h a b I univ n → boxLoss v h a b I J n := by
  refine ⟨⟨extend J ⁻¹' gainEvent v h a b I J,
    (gain_meas _ _ _ _ _ _).preimage (extend_meas _),?_⟩,
    ⟨extend J ⁻¹' (candidates v h a b I univ J)ᶜ,
    (candidates_meas _ _ _ _ _ _ _).compl.preimage (extend_meas _),?_⟩,
    fun _ H p hp hs _ => H p hp hs (fun _ _ => mem_univ _)⟩
  · intro n hn
    change clip e (e+t.toNNReal) J n ∈ gainEvent v h a b I J ↔ _
    rw [gain_iff (clip_regular hn)]
    constructor
    · intro H i hi j hj
      obtain ⟨p,hp,hs,he,hJ,hc⟩ := H i hi j hj
      exact ⟨p,(clip_across hn ht hab hJ).mp hp,hs,he,hJ,hc⟩
    · intro H i hi j hj
      obtain ⟨p,hp,hs,he,hJ,hc⟩ := H i hi j hj
      exact ⟨p,(clip_across hn ht hab hJ).mpr hp,hs,he,hJ,hc⟩
  · intro n hn
    change clip e (e+t.toNNReal) J n ∈ (candidates v h a b I univ J)ᶜ ↔ _
    rw [loss_iff (clip_regular hn)]
    exact ⟨fun H p hp hs hJ => H p ((clip_across hn ht hab hJ).mpr hp) hs hJ,
      fun H p hp hs hJ => H p ((clip_across hn ht hab hJ).mp hp) hs hJ⟩

end TetrominoDeposition.Sh.Upright.LocalBox
