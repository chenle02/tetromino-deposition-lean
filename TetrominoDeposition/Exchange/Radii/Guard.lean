/-
Le Chen. The guard P_r° of one radius r: the shell tests of the larger radii on the four
strips E:tt-four of r. It reads the strips only, and with it before and after the change of r
the inner shell tests and the exteriors of the larger radii are kept. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Patch
import TetrominoDeposition.Exchange.OptionsScales

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Fresh
open Shells.Variables (side Readers Band Scales readBand crop span outer test inside LocalTests)
open Cell (AxisZ RecordZ Copies Horizon Tag splice)
open Match (hole Adds SameStrips)

/-- One half of a regular axis. -/
lemma half_side {X : AxisZ} (hX : RegularAxis X) (e : Bool) : Half (side e X) := by
  cases e
  · exact (regular_iff.mp hX).2
  · exact (regular_iff.mp hX).1

/-- A band reads the launches in (inner, outer] only. -/
lemma crop_band {x y : RecordZ} {I : Band} (hx : Half x) (hy : Half y)
    (h : ∀ p t, (Variables.inner I).toNNReal < t → t ≤ (outer I).toNNReal →
      (Jump x p t ↔ Jump y p t)) : crop I x = crop I y := by
  let c : Horizon := fun _ => (outer I).toNNReal
  let b : Horizon := fun _ => (Variables.inner I).toNNReal
  have cut (z : RecordZ) : crop I (splice c 0 z) = crop I z :=
    crop_in (a := outer I) (fun p t ht => by simp [splice, c, min_eq_left ht]) le_rfl
  have e : splice b (splice c 0 x) 0 = splice b (splice c 0 y) 0 := by
    refine (off_iff b (in_half c hx) (in_half c hy)).2 fun p t ht => ?_
    rw [in_jump c hx, in_jump c hy]
    exact and_congr_right fun h2 => h p t ht h2
  rw [← cut x, ← cut y]
  exact crop_off e fun _ => le_rfl

/-- A shell test reads the launches of its own band only. -/
lemma test_same {U : Readers} {σ Z D : ℝ} {I : Band} {j : ℕ} {z z' : Copies}
    (hz : ∀ k, RegularAxis (side k z)) (hz' : ∀ k, RegularAxis (side k z'))
    (hs : ∀ k t p, Variables.inner I < |t| → |t| ≤ outer I →
      (Launch (side k z) t p ↔ Launch (side k z') t p)) :
    z ∈ test U σ Z D I j ↔ z' ∈ test U σ Z D I j := by
  have h0 : 0 ≤ Variables.inner I := by
    unfold Variables.inner span Variables.radius; split_ifs <;> positivity
  have key (k : Bool) : crop I (side I.1 (side k z)) = crop I (side I.1 (side k z')) := by
    refine crop_band (half_side (hz k) _) (half_side (hz' k) _) fun p t h1 h2 => ?_
    have ht : 0 < t := lt_of_le_of_lt zero_le h1
    have h1' : Variables.inner I < t := (Real.toNNReal_lt_iff_lt_coe h0).1 h1
    have h2' : (t:ℝ) ≤ outer I := (Real.le_toNNReal_iff_coe_le' ht).1 h2
    have ht' : (0:ℝ) < t := ht
    rw [half_launch (hz k) _ p ht, half_launch (hz' k) _ p ht]
    refine hs k _ p ?_ ?_ <;> split_ifs <;> simpa [abs_of_pos ht'] using ‹_›
  have e : readBand I z = readBand I z' := Prod.ext (key true) (key false)
  simp only [test, Variables.value, mem_ofPred_eq, e]

/-- The tests at the radii 2^j, j in J, on the four strips of the radius 2^l. -/
def strips (U : Readers) (σ Z D : ℝ) (l : ℕ) (J : Set ℕ) : Set Copies :=
  {z | ∀ j ∈ J, ∀ I : Band, I.2 = l ∨ I.2 = l+1 → z ∈ test U σ Z D I j}

variable {U : Readers} {σ Z D : ℝ} {l : ℕ} {J : Set ℕ}

theorem strips_meas {B : ℝ → ℝ} {M : Measure Copies} (hU : LocalTests B M U) (hD : 1 ≤ D) :
    MeasurableSet (strips U σ Z D l J) := by
  simp only [strips, ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun I =>
    MeasurableSet.iInter fun _ => (hU.split D hD σ Z 1 j).1 I

/-- The faces of the bands at and next to a radius 2^l, l ≥ 1. -/
lemma strip_faces (hl : 1 ≤ l) (I : Band) :
    (I.2 = l ∨ I.2 = l+1 → Variables.radius l/2 ≤ Variables.inner I ∧
      outer I ≤ 2*Variables.radius l) ∧
    (¬(I.2 = l ∨ I.2 = l+1) → outer I ≤ Variables.radius l/2 ∨
      2*Variables.radius l ≤ Variables.inner I) := by
  obtain ⟨e, k⟩ := I
  obtain ⟨m, rfl⟩ : ∃ m, l = m+1 := ⟨l-1, by omega⟩
  have hm : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  unfold outer Variables.inner span Variables.level Variables.radius
  cases k with
  | zero =>
    refine ⟨fun h => by simp at h, fun _ => .inl ?_⟩
    norm_num [pow_succ]
    linarith
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl | rfl : k = m ∨ k = m+1 := by omega
      · constructor <;> rw [pow_succ] <;> linarith
      · constructor <;> rw [pow_succ] <;> linarith
    · obtain h | h : k+1 ≤ m ∨ m+2 ≤ k := by omega
      · left
        have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
        rw [pow_succ] at this ⊢
        linarith
      · right
        have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
        rw [pow_add] at this
        rw [pow_succ]
        linarith

/-- The guard reads the four strips only. -/
theorem strips_reads (hl : 1 ≤ l) {z z' : Copies} (hz : ∀ k, RegularAxis (side k z))
    (hz' : ∀ k, RegularAxis (side k z'))
    (hs : ∀ k t p, Variables.radius l/2 < |t| → |t| ≤ 2*Variables.radius l →
      (Launch (side k z) t p ↔ Launch (side k z') t p)) :
    z ∈ strips U σ Z D l J ↔ z' ∈ strips U σ Z D l J := by
  refine forall_congr' fun j => imp_congr_right fun _ => forall_congr' fun I =>
    imp_congr_right fun hI => test_same hz hz' fun k t p h1 h2 => ?_
  have := (strip_faces hl I).1 hI
  exact hs k t p (this.1.trans_lt h1) (h2.trans this.2)

/-- Launches changed on the strips of 2^l alone keep the inner tests of a larger radius, if
the guard holds before and after. -/
theorem inside_kept (hl : 1 ≤ l) {h : ℝ} {j : ℕ} (hj : j ∈ J) {z z' : Copies}
    (hz : ∀ k, RegularAxis (side k z)) (hz' : ∀ k, RegularAxis (side k z'))
    (hs : ∀ k t p, ¬(Variables.radius l/2 < |t| ∧ |t| < 2*Variables.radius l) →
      (Launch (side k z) t p ↔ Launch (side k z') t p))
    (g : z ∈ strips U σ Z D l J) (g' : z' ∈ strips U σ Z D l J) :
    z ∈ inside U σ Z D h j ↔ z' ∈ inside U σ Z D h j := by
  refine forall_congr' fun I => imp_congr_right fun _ => ?_
  by_cases hI : I.2 = l ∨ I.2 = l+1
  · exact ⟨fun _ => g' j hj I hI, fun _ => g j hj I hI⟩
  · refine test_same hz hz' fun k t p h1 h2 => hs k t p fun h => ?_
    rcases (strip_faces hl I).2 hI with h3 | h3 <;> linarith [h.1, h.2]

section Change

variable {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {G : Set Pairs} {swap : Horizon → Pairs → Pairs}
  {fill : Horizon → Pairs → Clock × Clock → Pairs} {S : Scales} {r h : ℝ}
  {R : Type} [MeasurableSpace R] {pts : Clock × Clock → R → Bool → Set (ℝ × Tag)}
  {c : Clock × Clock → R → Clock × Clock} {b b' : Horizon}

/-- The guard of the Patch has the locality of the clause `outside`. -/
theorem guard_reads (hC : Translates C) (op : Operations C A G swap fill) (hl : 1 ≤ l)
    (hr : r = Variables.radius l) (hh : h < 1/2) (x y : Pairs)
    (hf : ∀ f, fill (hole S r D h) x f = fill (hole S r D h) y f) :
    x ∈ view C A ⁻¹' strips U σ Z D l J ↔ y ∈ view C A ⁻¹' strips U σ Z D l J := by
  have h0 : 0 < r := by rw [hr]; unfold Variables.radius; positivity
  refine same_test op (fun z _ z' _ _ hs => ?_) hf
  have hs' : SameStrips r (lens hC A z.1 z.2) (lens hC A z'.1 z'.2) := strips_same h0 hh hs
  refine strips_reads hl (view_regular hC A z) (view_regular hC A z') fun k t p h1 h2 => ?_
  rw [← hr] at h1 h2
  have := hs' k t h1.le h2 p
  cases k <;> exact this

/-- The change adds launches at r/2 < |t| < 2r and |x| < (D-1)W_r only, at every point. -/
lemma output_far (hC : Translates C) (H : Adds S r D pts c) (z : Pairs × R) (k : Bool)
    {t : ℝ} {p : Tag} (ht : ¬(r/2 < |t| ∧ |t| < 2*r ∧ |(p.1:ℝ)| < (D-1) * S.W r)) :
    Launch (side k (view C A (output hC A fill b c z))) t p ↔
      Launch (side k (view C A z.1)) t p := by
  have e (y : Pairs) : side k (view C A y) = (side k (lens hC A y.1 y.2)).1 := by
    cases k <;> rfl
  rw [e, e]
  unfold output
  split_ifs with hk
  · have h1 : lens hC A (trial hC A fill b c z).1 (trial hC A fill b c z).2 =
      target hC A c z := hk
    rw [h1]
    exact (H.adds _ _ k t p).trans
      ⟨fun g => g.resolve_right fun hn => ht ((H.inside _ _ k).2 _ hn), .inl⟩
  · rfl

/-- The change of r is not seen by the fillings of a hole that contains its launches. -/
theorem output_fills (hC : Translates C) (op : Operations C A G swap fill)
    (H : Adds S r D pts c) (hW : 0 ≤ S.W r) (hb : hole S r D 2 ≤ b') (z : Pairs × R)
    (f : Clock × Clock) : fill b' z.1 f = fill b' (output hC A fill b c z) f := by
  by_cases hk : z ∈ Kept hC A fill b c
  · by_cases hg : z.1 ∈ G
    · have e : output hC A fill b c z = trial hC A fill b c z := by
        rw [output, ite_eq_left hk]
      refine (op.outside b' z.1 _).2 (.inr ⟨hg, ?_, ?_, ?_⟩) f
      · rw [e]; exact (op.fill_good b z.1 _ hg).1
      · rw [e]; exact (op.cuts b z.1 _).2.symm
      · refine (same_iff (X := lens hC A z.1.1 z.1.2) (Y := lens hC A
          (output hC A fill b c z).1 (output hC A fill b c z).2)).2 fun k t p ho => ?_
        have key := (output_far (A := A) (b := b) (fill := fill) hC H z k (t := t) (p := p) ?_).symm
        · cases k <;> exact key
        · rintro ⟨-, h2, h3⟩
          have h4 : |(p.1:ℝ)| ≤ D * S.W r := by nlinarith
          have h5 := hb p
          unfold hole at h5
          rw [ite_eq_left h4] at h5
          exact not_lt.2 ((Real.toNNReal_le_toNNReal h2.le).trans h5) ho
    · have e : output hC A fill b c z = z.1 := by
        rw [output, ite_eq_left hk]; exact (op.off b z.1 hg).2 _
      rw [e]
  · rw [output, ite_eq_right hk]

/-- The clause `Locality.earlier` for one larger radius 2^j, whose hole b' contains the
launches of the change. The shell test there is `inside`, less a null set E. -/
theorem earlier_kept (hC : Translates C) (op : Operations C A G swap fill)
    (H : Adds S r D pts c) (hW : 0 ≤ S.W r) (hl : 1 ≤ l) (hr : r = Variables.radius l)
    (hb : hole S r D 2 ≤ b') {j : ℕ} (hj : j ∈ J) {ν : Measure (Clock × Clock)} {T : Set Pairs}
    {E : Set Pairs} {z : Pairs × R} (hE : z.1 ∈ E)
    (hE' : renewed ν (fill b) T (output hC A fill (hole S r D 2) c) z ∈ E)
    (g : z.1 ∈ view C A ⁻¹' strips U σ Z D l J)
    (g' : renewed ν (fill b) T (output hC A fill (hole S r D 2) c) z ∈
      view C A ⁻¹' strips U σ Z D l J) :
    let y := renewed ν (fill b) T (output hC A fill (hole S r D 2) c) z
    (∀ f, fill b' z.1 f = fill b' y f) ∧
      (z.1 ∈ view C A ⁻¹' inside U σ Z D h j ∩ E ↔
        y ∈ view C A ⁻¹' inside U σ Z D h j ∩ E) := by
  intro y
  rcases renewed_or (ν := ν) (fill := fill b) (T := T)
    (out := output hC A fill (hole S r D 2) c) z with e | e
  · have e' : y = z.1 := e
    rw [e']
    exact ⟨fun _ => rfl, Iff.rfl⟩
  · have e' : y = output hC A fill (hole S r D 2) c z := e
    refine ⟨fun f => by rw [e']; exact output_fills hC op H hW hb z f, ?_⟩
    refine and_congr (inside_kept hl hj (view_regular hC A z.1) (view_regular hC A y)
      (fun k t p ht => ?_) g g') ⟨fun _ => hE', fun _ => hE⟩
    rw [e']
    rw [← hr] at ht
    exact (output_far hC H z k fun h => ht ⟨h.1, h.2.1⟩).symm

end Change

/-- The launches of the change at one radius lie in the hole I of a radius b steps larger,
once 2^(1-b) ≤ h. -/
lemma holes_double {ρ n : ℝ} {S : Scales} {v : ℝ → ℝ} (phys : S.Physical v) (hD : 0 ≤ D)
    {h : ℝ} {b : ℕ} (hb : 2 ≤ h * 2^b) {i j : Fin (Ordered.dyadicCount n ρ)}
    (hij : i.val + b ≤ j.val) :
    hole S (Variables.radius (level ρ n j)) D 2 ≤
      hole S (Variables.radius (level ρ n i)) D h := by
  have h2 : Variables.radius (level ρ n j) * 2^b ≤ Variables.radius (level ρ n i) := by
    simp only [Variables.radius, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (level_gap (ρ := ρ) (n := n) hij)
  have h3 : 0 < Variables.radius (level ρ n j) := by unfold Variables.radius; positivity
  have h4 : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
  have h5 : 0 < h := by by_contra hh; nlinarith
  have hw : D * S.W (Variables.radius (level ρ n j)) ≤ D * S.W (Variables.radius (level ρ n i)) :=
    mul_le_mul_of_nonneg_left (width_mono phys h3 (by nlinarith)) hD
  intro p
  unfold hole
  by_cases hp : |(p.1 : ℝ)| ≤ D * S.W (Variables.radius (level ρ n j))
  · rw [ite_eq_left hp, ite_eq_left (hp.trans hw)]
    refine Real.toNNReal_le_toNNReal ?_
    calc _ ≤ (h * 2^b) * Variables.radius (level ρ n j) := mul_le_mul_of_nonneg_right hb h3.le
      _ = h * (Variables.radius (level ρ n j) * 2^b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 h5.le
  · rw [ite_eq_right hp]; exact zero_le

end TetrominoDeposition.Exchange.Radii
