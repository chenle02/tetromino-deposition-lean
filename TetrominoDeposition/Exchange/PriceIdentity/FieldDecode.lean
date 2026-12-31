/-
Le Chen. Measurable decoding of a clock field into counts and bits on regular
fields, and passage congruence when marks agree on all indices below a time cap.
Used to transport Cell.insertion to insertion events on (Counts, Bits).
-/

module
public import TetrominoDeposition.Ages.InsertRing
public import TetrominoDeposition.Cell.ColourJumps
public import TetrominoDeposition.Cell.LeftReading
public import TetrominoDeposition.Cell.PassageTarget
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

def countsOf (x : ClockField) : Counts := fun i t => x (i, true) t + x (i, false) t

lemma countsOf_fieldOf {n : Counts} (hn : regular n) (b : Bits) :
    countsOf (fieldOf n b) = n := by
  funext i t
  exact (decomposition n hn b).1 i t

lemma countsOf_meas : Measurable (countsOf : ClockField → Counts) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro t
  have h1 : Measurable (fun x : ClockField => x (i, true) t) :=
    (measurable_pi_apply t).comp (measurable_pi_apply (i, true))
  have h2 : Measurable (fun x : ClockField => x (i, false) t) :=
    (measurable_pi_apply t).comp (measurable_pi_apply (i, false))
  exact h1.add h2

def valAt (r : Time → ℕ) (u T : Time) : ℕ :=
  ⨅ k : ℕ, if u < CountingPath.d k ∧ CountingPath.d k ≤ T then r (CountingPath.d k) else r T

lemma valAt_eq {r : Time → ℕ} (hm : Monotone r) (hrc : IsCadlag r) {u T : Time} (huT : u ≤ T) :
    valAt r u T = r u := by
  have hbdd : BddBelow (Set.range (fun k : ℕ =>
      if u < CountingPath.d k ∧ CountingPath.d k ≤ T then r (CountingPath.d k) else r T)) :=
    ⟨0, by rintro y ⟨k, rfl⟩; exact Nat.zero_le _⟩
  have hle : r u ≤ valAt r u T := by
    apply le_ciInf
    intro k
    by_cases hk : u < CountingPath.d k ∧ CountingPath.d k ≤ T
    · rw [ite_eq_left hk]
      exact hm hk.1.le
    · rw [ite_eq_right hk]
      exact hm huT
  apply le_antisymm
  · by_cases hut : u = T
    · have hfk : ∀ k : ℕ, (if u < CountingPath.d k ∧ CountingPath.d k ≤ T then r (CountingPath.d k) else r T) = r u := by
        intro k
        have hnot : ¬ (u < CountingPath.d k ∧ CountingPath.d k ≤ T) := by
          rintro ⟨h1, h2⟩
          have hlt : u < T := lt_of_lt_of_le h1 h2
          rw [← hut] at hlt
          exact lt_irrefl _ hlt
        rw [ite_eq_right hnot, ← hut]
      exact (ciInf_le hbdd 0).trans_eq (hfk 0)
    · have huT' : u < T := lt_of_le_of_ne huT (fun h => hut h)
      by_contra hcon
      have hgt : r u < valAt r u T := lt_of_not_ge hcon
      have hrcT := hrc.isRightContinuous u
      have hev : ∀ᶠ v in 𝓝[>] u, r v = r u :=
        hrcT ((isOpen_discrete {r u}).mem_nhds (Set.mem_singleton _))
      have hIoo : ∀ᶠ v in 𝓝[>] u, v ∈ Set.Ioo u T := Ioo_mem_nhdsGT huT'
      obtain ⟨v, hv, hrv⟩ := (hIoo.and hev).exists
      obtain ⟨j, hj1, hj2⟩ := CountingPath.sample_between hv.1
      have hjcond : u < CountingPath.d j ∧ CountingPath.d j ≤ T := ⟨hj1, le_trans hj2.le hv.2.le⟩
      have hiv : valAt r u T ≤ r (CountingPath.d j) := by
        have hc : (⨅ k : ℕ, if u < CountingPath.d k ∧ CountingPath.d k ≤ T then r (CountingPath.d k) else r T) ≤
            (if u < CountingPath.d j ∧ CountingPath.d j ≤ T then r (CountingPath.d j) else r T) := ciInf_le hbdd j
        rw [ite_eq_left hjcond] at hc
        exact hc
      have hrj : r (CountingPath.d j) ≤ r v := hm hj2.le
      rw [hrv] at hrj
      exact (not_le_of_gt hgt) (hiv.trans hrj)
  · exact hle

def bitsOf (T : Time) (x : ClockField) : Bits :=
  fun p =>
    let u := arrival (countsOf x) p.1 T p.2
    if openCount (fun v => x (p.1, true) v) u < valAt (fun v => x (p.1, true) v) u T then true else false

lemma bitsOf_meas (T : Time) : Measurable (bitsOf T) := by
  apply Measurable.of_eval
  intro p
  have hu_meas : Measurable (fun x : ClockField => arrival (countsOf x) p.1 T p.2) :=
    (measurable_arrival p.1 T p.2).comp countsOf_meas
  apply Measurable.ite
  · apply measurableSet_lt
    · exact open_meas.comp ((measurable_pi_apply (p.1, true)).prodMk hu_meas)
    · apply Measurable.iInf
      intro k
      apply Measurable.ite
      · exact (measurableSet_lt hu_meas measurable_const).inter
          (measurableSet_le measurable_const measurable_const)
      · exact (measurable_pi_apply (CountingPath.d k)).comp (measurable_pi_apply (p.1, true))
      · exact (measurable_pi_apply T).comp (measurable_pi_apply (p.1, true))
  · exact measurable_const
  · exact measurable_const

lemma bitsOf_spec {n : Counts} (hn : regular n) (b : Bits) {T : Time} {a : ℤ} {k : ℕ}
    (hk : k < n a T) :
    bitsOf T (fieldOf n b) (a, k) = b (a, k) := by
  have hco : countsOf (fieldOf n b) = n := countsOf_fieldOf hn b
  have hregT : regular (stream true n b) := ((decomposition n hn b).2 true).1
  have hmT : Monotone (stream true n b a) := (hregT a).2.1
  have hcadT : IsCadlag (stream true n b a) := (hregT a).2.2.1
  have hzT : stream true n b a 0 = 0 := (hregT a).1
  dsimp only [bitsOf]
  rw [hco]
  set u := arrival n a T k with hu_def
  have huT : u ≤ T := arrival_horizon n a T k
  have huspec := arrival_spec hn hk
  have huc : openCount (fun v => fieldOf n b (a, true) v) u =
      leftLim (stream true n b a) u := open_read hzT hmT u
  have hv : valAt (fun v => fieldOf n b (a, true) v) u T = stream true n b a u :=
    valAt_eq hmT hcadT huT
  rw [huc, hv]
  have hcond : leftLim (stream true n b a) u < stream true n b a u ↔ b (a, k) = true := by
    constructor
    · intro hlt
      have hsr : ring (stream true n b) a u := ⟨huspec.1.1, hlt⟩
      have hb := (stream_ring hn b true).mp hsr
      rw [huspec.2] at hb
      exact hb.2
    · intro hb
      have hsr : ring (stream true n b) a u := by
        apply (stream_ring hn b true).mpr
        exact ⟨huspec.1, by rw [huspec.2]; exact hb⟩
      exact hsr.2
  by_cases hc : leftLim (stream true n b a) u < stream true n b a u
  · rw [ite_eq_left hc]
    exact (hcond.mp hc).symm
  · rw [ite_eq_right hc]
    cases hbv : b (a, k) with
    | false => rfl
    | true => exact absurd (hcond.mpr hbv) hc

lemma insertAt_eq_fieldOf {n : Counts} (hn : regular n) (b : Bits) (z : ℤ) (u : Time) :
    insertAt (z, true) u (fieldOf n b) = fieldOf (Ages.Insert.addRing z u n)
      (Ages.Insert.addBit z (n z u) true b) := by
  funext q v
  obtain ⟨y, e⟩ := q
  exact (Ages.Insert.stream_add hn true e b y v).symm

lemma fire_iff_of_bits {n : Counts} (hn : regular n) {b₁ b₂ : Bits} {T u : Time}
    (hu : u ≤ T) (hbits : ∀ a k, k < n a T → b₁ (a, k) = b₂ (a, k)) (a : ℤ) (g : Mark) :
    fires n (marks b₁) a u g ↔ fires n (marks b₂) a u g := by
  unfold fires
  have hmk_iff (hr : ring n a u) : marks b₁ (a, leftLim (n a) u) = marks b₂ (a, leftLim (n a) u) := by
    have hk : leftLim (n a) u < n a T := lt_of_lt_of_le hr.2 ((hn a).2.1 hu)
    unfold marks
    rw [hbits a (leftLim (n a) u) hk]
  constructor
  · rintro ⟨hr, hb⟩
    exact ⟨hr, (hmk_iff hr).symm.trans hb⟩
  · rintro ⟨hr, hb⟩
    exact ⟨hr, (hmk_iff hr).trans hb⟩

lemma cover_iff_of_bits {n : Counts} (hn : regular n) {b₁ b₂ : Bits} {T u : Time}
    (hu : u ≤ T) (hbits : ∀ a k, k < n a T → b₁ (a, k) = b₂ (a, k)) (x : ℤ) :
    cover n (marks b₁) x u ↔ cover n (marks b₂) x u := by
  unfold cover
  constructor
  · rintro ⟨a, g, hf, hfp⟩
    exact ⟨a, g, (fire_iff_of_bits hn hu hbits a g).mp hf, hfp⟩
  · rintro ⟨a, g, hf, hfp⟩
    exact ⟨a, g, (fire_iff_of_bits hn hu hbits a g).mpr hf, hfp⟩

lemma route_transfer {n : Counts} {b₁ b₂ : Bits} (hn : regular n) {T : Time}
    (hbits : ∀ a k, k < n a T → b₁ (a, k) = b₂ (a, k)) {s : Time}
    {x w cs y q} (hr : Route n (marks b₁) s x w cs y q) (hw : ∀ v ∈ w, v ≤ T) :
    Route n (marks b₂) s x w cs y q := by
  revert hw
  induction hr with
  | @stop x w hnone =>
      intro hw
      apply Route.stop
      intro v hv hcov
      exact hnone v hv ((cover_iff_of_bits hn (hw v hv) hbits x).mpr hcov)
  | @step x w u a g c rest y z hu hfire hhit hlast hread htail ih =>
      intro hw
      have huT : u ≤ T := hw u hu
      refine Route.step hu ((fire_iff_of_bits hn huT hbits a g).mp hfire) hhit ?_ hread ?_
      · intro v hv hcov
        exact hlast v hv ((cover_iff_of_bits hn (hw v hv) hbits x).mpr hcov)
      · apply ih
        intro v hv
        exact le_trans (le_of_lt hv.2) huT

lemma weightsAt_eq_of_bits {n : Counts} (hn : regular n) {b₁ b₂ : Bits} {T : Time}
    (hbits : ∀ a k, k < n a T → b₁ (a, k) = b₂ (a, k)) {s t : Time} (ht : t ≤ T)
    (x y : ℤ) :
    weightsAt n (marks b₁) s t x y = weightsAt n (marks b₂) s t x y := by
  apply Set.ext
  intro q
  constructor
  · rintro ⟨cs, hcs⟩
    exact ⟨cs, route_transfer hn hbits hcs (fun v hv => le_trans hv.2 ht)⟩
  · rintro ⟨cs, hcs⟩
    have hbits' : ∀ a k, k < n a T → b₂ (a, k) = b₁ (a, k) := fun a k hk => (hbits a k hk).symm
    exact ⟨cs, route_transfer hn hbits' hcs (fun v hv => le_trans hv.2 ht)⟩

lemma passage_eq_of_bits {n : Counts} (hn : regular n) {b₁ b₂ : Bits} {T : Time}
    (hbits : ∀ a k, k < n a T → b₁ (a, k) = b₂ (a, k)) {s t : Time} (ht : t ≤ T)
    (x y : ℤ) :
    passage n (marks b₁) s t x y = passage n (marks b₂) s t x y := by
  unfold passage
  rw [weightsAt_eq_of_bits hn hbits ht x y]

end TetrominoDeposition.Exchange.PriceIdentity
