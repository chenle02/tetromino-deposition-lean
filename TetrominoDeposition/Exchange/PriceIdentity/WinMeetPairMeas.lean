/-
Le Chen. The post-insertion winner-pair condition WinMeetPair and a globally
measurable field test on ClockField x Time agreeing with it on good fields.
-/

module
public import TetrominoDeposition.Exchange.PriceCoresTarget
public import TetrominoDeposition.Exchange.PriceIdentity.RelPosMeas
public import TetrominoDeposition.Exchange.PriceIdentity.FieldDecode

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma insEvent_eq_winMeetPair (n : Counts) (b : Bits) (hor : Time) (horReal : ℝ)
    (l : Ordered.Offers) (o : Cut) (zIns : ℤ) :
    PriceSample.insEvent n b hor horReal l o zIns =
      WinMeetPair
        (Ages.Insert.addRing zIns ((horReal - o.1).toNNReal) n)
        (Ages.Insert.addBit zIns (n zIns ((horReal - o.1).toNNReal)) true b)
        hor l o.2 ((horReal - o.1).toNNReal) (horReal - o.1) := rfl

lemma eq_pos_pos_rel {X : Type*} [MeasurableSpace X] {G : Set X}
    {n : X → Counts} {b : X → Bits} {hor : Time} {l : Ordered.Offers} {τ : X → Time}
    (h0 : RelValues G n b (fun _ => 0) (fun _ => hor))
    (h1 : RelValues G n b (fun _ => 0) τ) (h2 : RelValues G n b τ (fun _ => hor)) :
    RelMeas G (fun x =>
      PriceSample.posA (n x) (b x) hor l (τ x) = PriceSample.posJ (n x) (b x) hor l (τ x)) := by
  have hA := relPosA_value (l := l) h0 h1 h2
  have hJ := relPosJ_value (l := l) h0 h1 h2
  have hex := relMeas_ex (fun m : ℤ => (hA m).and (hJ m))
  apply hex.congr
  intro x _
  constructor
  · rintro ⟨m, hm1, hm2⟩
    rw [hm1, hm2]
  · intro heq
    exact ⟨PriceSample.posJ (n x) (b x) hor l (τ x), heq, rfl⟩

lemma winMeetPair_rel {X : Type*} [MeasurableSpace X] {G : Set X}
    {Nf : X → Counts} {Bf : X → Bits} (hN : Measurable Nf) (hB : Measurable Bf)
    (hg : ∀ x ∈ G, Graphical.good (Nf x)) (hor : Time) (l : Ordered.Offers) (z : ℤ)
    {rfun : X → ℝ} (hrf : Measurable rfun) :
    RelMeas G (fun x =>
      WinMeetPair (Nf x) (Bf x) hor l z (rfun x).toNNReal (rfun x)) := by
  have h0 : RelValues G Nf Bf (fun _ => 0) (fun _ => hor) :=
    values_fixed_rel hN hB hg 0 hor
  have h1 : RelValues G Nf Bf (fun _ => 0) (fun x => (rfun x).toNNReal) :=
    values_to_rel hN hB hg hrf
  have h2 : RelValues G Nf Bf (fun x => (rfun x).toNNReal) (fun _ => hor) :=
    values_from_rel hN hB hg hrf hor
  have hA : RelMeas G (fun x => PriceSample.posA (Nf x) (Bf x) hor l (rfun x).toNNReal = z) :=
    relPosA_value (l := l) h0 h1 h2 z
  have hJ : RelMeas G (fun x => PriceSample.posJ (Nf x) (Bf x) hor l (rfun x).toNNReal = z + 1) :=
    relPosJ_value (l := l) h0 h1 h2 (z + 1)
  have heq : ∀ q : ℚ, RelMeas G (fun x =>
      PriceSample.posA (Nf x) (Bf x) hor l (Real.toNNReal (q:ℝ)) =
        PriceSample.posJ (Nf x) (Bf x) hor l (Real.toNNReal (q:ℝ))) := by
    intro q
    have h0q := values_fixed_rel hN hB hg 0 (Real.toNNReal (q:ℝ))
    have h1q := values_fixed_rel hN hB hg 0 (Real.toNNReal (q:ℝ))
    have h2q := values_fixed_rel hN hB hg (Real.toNNReal (q:ℝ)) hor
    exact eq_pos_pos_rel (l := l) (τ := fun _ => Real.toNNReal (q:ℝ)) h0 h1q h2q
  have hqcond : ∀ e : ℚ, RelMeas G (fun x => ∀ q : ℚ,
      rfun x - (e:ℝ) < (q:ℝ) → 0 < (q:ℝ) → (q:ℝ) < rfun x →
        PriceSample.posA (Nf x) (Bf x) hor l (Real.toNNReal (q:ℝ)) =
          PriceSample.posJ (Nf x) (Bf x) hor l (Real.toNNReal (q:ℝ))) := by
    intro e
    apply relMeas_all
    intro q
    have hA1 : RelMeas G (fun x => rfun x - (e:ℝ) < (q:ℝ)) :=
      relMeas_of_set G (measurableSet_lt (hrf.sub measurable_const) measurable_const)
    have hA2 : RelMeas G (fun _ : X => (0:ℝ) < (q:ℝ)) := relMeas_const _
    have hA3 : RelMeas G (fun x => (q:ℝ) < rfun x) :=
      relMeas_of_set G (measurableSet_lt measurable_const hrf)
    exact hA1.imp (hA2.imp (hA3.imp (heq q)))
  unfold WinMeetPair
  exact hA.and (hJ.and (relMeas_ex (fun e : ℚ => (relMeas_const ((0:ℝ) < (e:ℝ))).and (hqcond e))))

lemma exists_field_test {hor : Time} {l : Ordered.Offers} {z : ℤ}
    (G : Set (ClockField × Time)) (hg : ∀ q ∈ G, good (countsOf q.1)) :
    ∃ F : ClockField × Time → ℝ≥0∞, Measurable F ∧
      ∀ q ∈ G, F q = (if WinMeetPair (countsOf q.1) (bitsOf hor q.1) hor l z q.2 (q.2 : ℝ)
        then (1:ℝ≥0∞) else 0) := by
  classical
  have hcast : ∀ u : Time, ((u : ℝ)).toNNReal = u :=
    fun u => by exact_mod_cast Real.coe_toNNReal (u : ℝ) u.coe_nonneg
  have hrel := winMeetPair_rel (G := G)
    (Nf := fun q : ClockField × Time => countsOf q.1)
    (Bf := fun q : ClockField × Time => bitsOf hor q.1)
    (countsOf_meas.comp measurable_fst)
    ((bitsOf_meas hor).comp measurable_fst)
    hg hor l z (rfun := fun q : ClockField × Time => (q.2 : ℝ))
    (by fun_prop)
  have hrel' : RelMeas G (fun q : ClockField × Time =>
      WinMeetPair (countsOf q.1) (bitsOf hor q.1) hor l z q.2 ((q.2 : ℝ))) := by
    apply hrel.congr
    intro q _
    rw [hcast q.2]
  obtain ⟨T, hTm, hT⟩ := hrel'
  refine ⟨fun q => if q ∈ T then (1:ℝ≥0∞) else 0,
    Measurable.ite hTm measurable_const measurable_const, ?_⟩
  intro q hqG
  simp [hT q hqG]

end TetrominoDeposition.Exchange.PriceIdentity
