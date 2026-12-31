/- Le Chen. Geometric layers, L1 for T:goe-flat. Adapted from Goe/ExpArrayProof.lean, retaining
ExpLayer's row conventions. -/
module

public import TetrominoDeposition.Goe.GeoLayer.Rows

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Measure
open TetrominoDeposition.Goe.ExpLayer

namespace TetrominoDeposition.Goe.Geo

namespace Layer

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a b : ℝ} {W : Ω → ℤ → ℝ}
  {η : Ω → ℕ → ℤ → ℝ}

/-- The laws of the entries of the state. -/
def stateLaw (a b : ℝ) : ℤ ⊕ ℕ × ℤ → Measure ℝ := Sum.elim (fun _ => geoStep a b) fun _ => geoLaw (1 / 2)

lemma stateLaw_probability (hR : EdgeRatios a b) (s : ℤ ⊕ ℕ × ℤ) :
    IsProbabilityMeasure (stateLaw a b s) := by
  have := fair_prob
  have := geoStep_prob hR
  unfold stateLaw
  infer_instance

lemma state_start [IsProbabilityMeasure P] (hR : EdgeRatios a b)
    (h : GeoStart P a b W η) :
    HasLaw (fun ω => state (W ω) (η ω) 0) (infinitePi (stateLaw a b)) P := by
  have := stateLaw_probability hR
  have e : (fun ω => state (W ω) (η ω) 0) =
      fun ω s => Sum.elim (diff (W ω)) (fun p : ℕ × ℤ => η ω p.1 p.2) s := by
    funext ω s
    rcases s with i | p <;> simp [state, rows]
  rw [e]
  refine (joint_iff (X := fun s ω => Sum.elim (diff (W ω)) (fun p : ℕ × ℤ => η ω p.1 p.2) s)).2
    ⟨?_, h.independent⟩
  rintro (i | p)
  exacts [h.step i, h.weight p.1 p.2]

/-- The state seen from the layer l: its row, its weights, and the other variables. -/
lemma state_open (hR : EdgeRatios a b) {l : ℕ}
    (h : HasLaw (fun ω => state (W ω) (η ω) l) (infinitePi (stateLaw a b)) P) :
    Joint P (geoStep a b) (geoLaw (1 / 2)) (fun _ : {k : ℕ // k ≠ l} × ℤ => geoLaw (1 / 2))
      (fun ω => diff (rows (W ω) (η ω) l)) (fun ω => η ω l)
      fun ω r => state (W ω) (η ω) l (.inr (r.1, r.2)) := by
  have := stateLaw_probability hR
  let f : (ℤ ⊕ ℤ) ⊕ {k : ℕ // k ≠ l} × ℤ → ℤ ⊕ ℕ × ℤ :=
    Sum.elim (Sum.elim .inl fun i => .inr (l, i)) fun r => .inr (r.1, r.2)
  have inj : Function.Injective f := by
    rintro ((i | i) | ⟨⟨k, hk⟩, i⟩) ((j | j) | ⟨⟨m, hm⟩, j⟩) h <;>
      simp_all [f, eq_comm] <;> omega
  have := law_precomp h inj
  unfold Joint
  convert this using 1
  · funext ω s; rcases s with (i | i) | r <;> simp [f, state]
  · congr 1; funext s; rcases s with (i | i) | r <;> rfl

lemma state_next (hR : EdgeRatios a b) {l : ℕ}
    (h : HasLaw (fun ω => state (W ω) (η ω) l) (infinitePi (stateLaw a b)) P) :
    HasLaw (fun ω => state (W ω) (η ω) (l + 1)) (infinitePi (stateLaw a b)) P := by
  classical
  have := fair_prob
  have := geoStep_prob hR
  have next := layer hR (state_open hR h)
  let g : ℤ ⊕ ℕ × ℤ → (ℤ ⊕ ℤ) ⊕ {k : ℕ // k ≠ l} × ℤ :=
    Sum.elim (fun i => .inl (.inl i)) fun p =>
      if q : p.1 = l then .inl (.inr p.2) else .inr (⟨p.1, q⟩, p.2)
  have inj : Function.Injective g := by
    rintro (i | ⟨k, i⟩) (j | ⟨m, j⟩) h
    · simpa [g] using h
    · by_cases hm : m = l <;> simp [g, hm] at h
    · by_cases hk : k = l <;> simp [g, hk] at h
    · by_cases hk : k = l <;> by_cases hm : m = l <;> simp_all [g]
  have := law_precomp next inj
  convert this using 1
  · funext ω s
    rcases s with i | ⟨k, i⟩
    · rfl
    · by_cases hk : k = l
      · subst hk
        simp [g, state, backs]
      · have : k ≤ l ↔ k < l := by omega
        simp [g, state, hk, this]
  · congr 1
    funext s
    rcases s with i | ⟨k, i⟩
    · rfl
    · by_cases hk : k = l <;> simp [g, stateLaw, hk]

lemma state_law [IsProbabilityMeasure P] (hR : EdgeRatios a b) (h : GeoStart P a b W η)
    (l : ℕ) : HasLaw (fun ω => state (W ω) (η ω) l) (infinitePi (stateLaw a b)) P := by
  induction l with
  | zero => exact state_start hR h
  | succ l ih => exact state_next hR ih

/-- The edge differences of the layer k. -/
lemma edge_laws [IsProbabilityMeasure P] (hR : EdgeRatios a b) (h : GeoStart P a b W η)
    (k : ℕ) : TwoRows P (geoLaw a) (geoLaw b)
      (fun ω i => rows (W ω) (η ω) (k + 1) i - rows (W ω) (η ω) k i)
      fun ω i => rows (W ω) (η ω) (k + 1) i - rows (W ω) (η ω) k (i + 1) := by
  have := geoLaw_prob hR.1.le hR.2.1
  have := geoLaw_prob hR.2.2.1.le hR.2.2.2.1
  have := fair_prob
  exact rows_of_joint (edges hR (state_open hR (state_law hR h k)))

end Layer

theorem geoReverseArray : GeoReverseArray := by
  intro a b hR Ω _ P _ W η h l
  have := Layer.stateLaw_probability hR
  let f : ℤ ⊕ Fin l × ℤ → ℤ ⊕ ℕ × ℤ := Sum.map id (Prod.map Fin.val id)
  have inj : Function.Injective f :=
    Function.injective_id.sumMap (Fin.val_injective.prodMap Function.injective_id)
  have e : (fun (s : ℤ ⊕ Fin l × ℤ) ω => state (W ω) (η ω) l (f s)) = fun s ω =>
      Sum.elim (diff (rows (W ω) (η ω) l)) (fun p => backs (W ω) (η ω) p.1 p.2) s := by
    funext s ω
    rcases s with i | ⟨k, i⟩ <;> simp [f, state]
  obtain ⟨ha, hb⟩ := (joint_iff (X := fun s ω => state (W ω) (η ω) l (f s))).1
    (law_precomp (Layer.state_law hR h l) inj)
  rw [e] at hb
  have a' (s) : HasLaw (fun ω => Sum.elim (diff (rows (W ω) (η ω) l))
      (fun p : Fin l × ℤ => backs (W ω) (η ω) p.1 p.2) s) (Layer.stateLaw a b (f s)) P :=
    (congrFun e s : (fun ω => state (W ω) (η ω) l (f s)) = _) ▸ ha s
  exact ⟨fun i => a' (.inl i), fun k i => a' (.inr (k, i)), hb⟩

end TetrominoDeposition.Goe.Geo
