/-
Le Chen. An attained maximum at a jointly chosen level. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.SeeScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)
open Variables (Scales)

variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → AxisZ} {a T b w : ℝ}
  {m : ℕ} {l : Layout m} {r : Ω → Fin m → ℝ} {s : Ω → ℝ}

lemma Visible.maximum (hY : Measurable Y) (hr : Measurable r) {E : Ω → ℝ → Prop}
    (h : ∀ s, Measurable s → Visible Y (fun x => E x (s x))) :
    Visible Y (fun x => ∃ s : ℝ, Maximum (slab a T (Y x)) (l.price (r x)) ↑s ∧ E x s) := by
  have H : Visible Y (fun x => ∃ p s, Scores (slab a T (Y x)) (l.price (r x)) p s ∧
      (¬ ∃ q t, Scores (slab a T (Y x)) (l.price (r x)) q t ∧ s < t) ∧ E x s) := by
    refine Visible.score hY hr fun _ s _ hs => Visible.and (Visible.neg ?_) (h s hs)
    exact Visible.score hY hr fun _ _ _ ht => Visible.of_meas (measurableSet_lt hs ht)
  refine H.congr fun x _ => ⟨?_,?_⟩
  · rintro ⟨p,s,hp,hn,he⟩
    exact ⟨s,maximum_iff.mpr ⟨⟨p,hp⟩,fun q t hq =>
      le_of_not_gt fun h' => hn ⟨q,t,hq,h'⟩⟩,he⟩
  · rintro ⟨s,hm,he⟩
    obtain ⟨⟨p,hp⟩,hh⟩ := maximum_iff.mp hm
    exact ⟨p,s,hp,fun ⟨q,t,hq,ht⟩ => ht.not_ge (hh _ _ hq),he⟩

lemma hits_joint (a T b : ℝ) (l : Layout m) : Joint (Hits a T b l) := by
  apply Visible.joint
  unfold Hits
  refine Visible.maximum measurable_snd (measurable_fst.comp measurable_fst) fun s hs => ?_
  have hz : Measurable (fun x : ((Fin m → ℝ) × ℝ) × AxisZ => x.1.2) :=
    measurable_snd.comp measurable_fst
  exact Visible.of_meas ((measurableSet_le hz hs).inter
    (measurableSet_le hs (hz.add measurable_const)))

end TetrominoDeposition.Shells.Diameter
