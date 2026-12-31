/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ WeightedDraw,
DrawMenuCount, DrawMenu, BadGate, BadMenu.
-/
module

public import TetrominoDeposition.Cell.SiteRedrawWeight
public import TetrominoDeposition.Sh.UprightContacts.Core.Order
public import TetrominoDeposition.Sh.UprightContacts.Core.Reader
public import TetrominoDeposition.Sh.UprightContacts.Core.Mark
public import TetrominoDeposition.Sh.UprightContacts.Core.Redraw
public import TetrominoDeposition.Cell.RedrawTarget
public import TetrominoDeposition.Sh.UprightContacts.Core.Cumulative

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Cell (Bits ClockField clocksOf clocks_meas)
open Cell.BoxRedraw (redraw redraw_meas)
open Cell.Competition (redraw_lintegral)

/-- A deterministic countable menu of redraws. At each old record of positive
weight one choice succeeds with probability at least ε. The new weights can
include tests of the unchanged prefix. No selection function is required. -/
lemma weighted_draw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} (hc : MarkedClocks α μ N M)
    {ι : Type*} [Countable ι] (S : ι → Set ℤ) (u v : ι → Time) (huv : ∀ q, u q ≤ v q)
    {ε : ℝ≥0∞} (hε : ε ≠ ∞) (W : Ω → ℝ≥0∞) (K : ι → ClockField → ℝ≥0∞)
    (mK : ∀ q, Measurable (K q))
    (win : ∀ᵐ x ∂μ, W x ≠ 0 → ∃ q,
      ε ≤ μ {y | W x ≤ K q (redraw (S q) (u q) (v q) (clocksOf N M x) (clocksOf N M y))}) :
    ε * (∫⁻ x, W x ∂μ) ≤ ∫⁻ x, ∑' q, K q (clocksOf N M x) ∂μ := by
  let X := clocksOf N M
  let Y := fun (q : ι) (p : Ω × Ω) => K q (redraw (S q) (u q) (v q) (X p.1) (X p.2))
  have mX : Measurable X := clocks_meas hc
  have mY : ∀ q, Measurable (Y q) := fun q => (mK q).comp
    ((redraw_meas _ _ _).comp ((mX.comp measurable_fst).prodMk (mX.comp measurable_snd)))
  calc
    ε * (∫⁻ x, W x ∂μ) ≤ ∫⁻ p, ∑' q, Y q p ∂μ.prod μ := by
      rw [← lintegral_const_mul' _ _ hε, lintegral_prod _ (Measurable.tsum mY).aemeasurable]
      refine lintegral_mono_ae ?_
      filter_upwards [win] with x hx
      by_cases h : W x = 0
      · rw [h, mul_zero]
        exact bot_le
      obtain ⟨q,hq⟩ := hx h
      rw [mul_comm]
      have my : Measurable (fun y => Y q (x,y)) := (mY q).comp measurable_prodMk_left
      calc
        W x * ε ≤ W x * μ {y | W x ≤ Y q (x,y)} := mul_le_mul_right hq _
        _ ≤ ∫⁻ y, Y q (x,y) ∂μ := mul_meas_ge_le_lintegral my _
        _ ≤ _ := lintegral_mono fun y => le_tsum (fun j => Y j (x,y)) q
    _ = _ := by
      rw [lintegral_tsum (fun q => (mY q).aemeasurable),
        lintegral_tsum (f := fun q x => K q (clocksOf N M x)) (fun q => ((mK q).comp mX).aemeasurable)]
      exact tsum_congr fun q => redraw_lintegral hc (S q) (huv q) (mK q)

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts.DrawMenu

/-- The centre can be anywhere within D steps of the switch, endpoints included. -/
lemma offset {i z : ℤ} {D : ℕ} (h : |z-i| ≤ (D : ℤ)) :
    ∃ d : Fin (2*D+1), i + d.val - (D : ℤ) = z := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  refine ⟨⟨(z-i+D).toNat, by omega⟩, ?_⟩
  change i + ((z-i+D).toNat : ℤ) - (D : ℤ) = z
  omega

/-- Sum a gated charge over all switch positions, levels and offsets.
Only one switch position can have a nonempty gate on this record. -/
lemma count {β : Type*} (K D : ℕ) (G : ℤ → Set β) (g : β → ℝ≥0∞) (x : β)
    (hu : ∀ i j, x ∈ G i → x ∈ G j → i = j) :
    (∑' q : ℤ × Fin K × Fin (2*D+1), (G q.1).indicator g x) ≤
      ((K : ℝ≥0∞) * ((2*D+1 : ℕ) : ℝ≥0∞)) * g x := by
  rw [tsum_prod']
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  by_cases he : ∃ i, x ∈ G i
  · obtain ⟨i,hi⟩ := he
    rw [tsum_eq_single i]
    · rw [indicator_of_mem hi]
    · intro j hj
      have h : x ∉ G j := fun h => hj (hu j i h hi)
      rw [indicator_of_notMem h, mul_zero]
  · have hz : ∀ i, (G i).indicator g x = 0 :=
      fun i => indicator_of_notMem (fun hi => he ⟨i,hi⟩) _
    simp only [hz, mul_zero, tsum_zero]
    exact bot_le

end TetrominoDeposition.Sh.Upright.IntegerContacts.DrawMenu

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Cell (ClockField fieldOf clocksOf restart_meas)
open Cell.Competition (countsOf countsOf_field countsOf_meas)
open Cell.BoxRedraw (redraw)
open Cell.Redraw (prefixAt)

/-- No measurable choice of redraw level or centre is needed. The switch
in the old record is readable from the unchanged prefix of the new one. -/
lemma draw_menu {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω → Counts} (hc : MarkedClocks 1 μ N (fun _ => full))
    (hp : PathMaxima) (hs : ScoreMaxima) {s t : Time} (hst : s ≤ t)
    {A B : Sources} (hAB : Separated A B) (a : ℤ) (L : ℕ) (R : ℝ) (k : ℕ) (X : ℝ)
    {K D : ℕ} (S : ℤ → Set ℤ) (u v : Fin K → Time)
    (huv : ∀ j, u j ≤ v j) (hvs : ∀ j, v j ≤ s)
    {ε : ℝ≥0∞} (hε : ε ≠ ∞) (W : Ω → ℝ≥0∞)
    (win : ∀ᵐ x ∂μ, W x ≠ 0 → ∃ (j : Fin K) (z i : ℤ), |z-i| ≤ (D : ℤ) ∧
      opposite (priced (N x) t s A B a i) (priced (N x) t s A B a (i+1)) ∧
      ε ≤ μ {y | W x ≤ charge (countsOf (redraw (S z) (u j) (v j)
        (fieldOf (N x) full) (fieldOf (N y) full))) t A B a L R k X (s : ℝ)}) :
    ε * (∫⁻ x, W x ∂μ) ≤ ((K : ℝ≥0∞) * ((2*D+1 : ℕ) : ℝ≥0∞)) *
      ∫⁻ x, charge (N x) t A B a L R k X (s : ℝ) ∂μ := by
  obtain ⟨f,mf,hf⟩ := charge_reader hp hs t A B a L R k X
    (fun i => markedCuts_reader hp hs t A B a i R)
  choose G mG hG using opposite_reader hp hst A B a
  let T := fun i => prefixAt s ⁻¹' G i
  let g := fun x : ClockField => f (countsOf x, (s : ℝ))
  let O := clocksOf N (fun _ => full)
  have mg : Measurable g := mf.comp (countsOf_meas.prodMk measurable_const)
  have mT : ∀ i, MeasurableSet (T i) := fun i => restart_meas (fun _ => s) (mG i)
  let Q := ℤ × Fin K × Fin (2*D+1)
  let box := fun q : Q => S (q.1 + q.2.2.val - (D : ℤ))
  let H := fun q : Q => (T q.1).indicator g
  have mH : ∀ q, Measurable (H q) := fun q => mg.indicator (mT q.1)
  have fresh := ae_all_iff.mpr fun j : Fin K => ae_all_iff.mpr fun z : ℤ =>
    Measure.ae_ae_of_ae_prod (redraw_good_prefix hc (S z) (huv j) (hvs j) t)
  refine (weighted_draw hc box (fun q => u q.2.1) (fun q => v q.2.1)
    (fun q => huv q.2.1) hε W H mH ?_).trans ?_
  · filter_upwards [win, fresh, (depth_and_good hc.1).2] with x hx herr hn hW
    obtain ⟨j,z,i,hzi,hi,hw⟩ := hx hW
    obtain ⟨d,hd⟩ := DrawMenu.offset hzi
    refine ⟨(i,j,d), hw.trans (measure_mono_ae ?_)⟩
    filter_upwards [herr j z] with y hy hyW
    let Z := redraw (S z) (u j) (v j) (O x) (O y)
    have hZ : good (countsOf Z) := hy.2.1
    have eZ : prefixAt s (O x) = prefixAt s Z := hy.2.2.1
    have hz : Z ∈ T i := by
      change prefixAt s Z ∈ G i
      rw [← eZ]
      exact (hG i _ hn).mpr hi
    change W x ≤ (T i).indicator g
      (redraw (S (i + d.val - (D : ℤ))) (u j) (v j) (O x) (O y))
    rw [hd]
    change W x ≤ (T i).indicator g Z
    rw [indicator_of_mem hz]
    exact le_trans hyW (hf _ hZ (s : ℝ)).symm.le
  · rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono_ae ?_
    filter_upwards [(depth_and_good hc.1).2] with x hn
    have e : g (O x) = charge (N x) t A B a L R k X (s : ℝ) := by
      have h : countsOf (O x) = N x := countsOf_field hn.1 full
      unfold g
      rw [h, hf _ hn]
    rw [← e]
    refine DrawMenu.count K D T g (O x) ?_
    intro i j hi hj
    exact (arrivalMonge hp hn hst hAB).opposite_unique ((hG i _ hn).mp hi) ((hG j _ hn).mp hj)

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Cell (Bits ClockField fieldOf stream_measurable restart_meas)
open Cell.Redraw (TestList failed gate)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}
    {s t : Time} {A B : Sources} {om c₀ K c h J D c' : ℝ}
    {lev : ℤ → ℕ → ℕ} {u : ℤ → ℕ → Time} {z : ℤ → ℕ → ℤ}
    {F : ℤ → ℕ → Set ClockField} {G : ℤ → Set ClockField}

/-- All tests at the opposite-colour site are active. -/
def badGate (N : Ω → Counts) (s : Time) (G : ℤ → Set ClockField)
    (F : ℤ → ℕ → Set ClockField) : Set Ω :=
  ⋃ i, gate N (fun _ => full) s (G i) ∩
    {p | fieldOf (N p) full ∈ failed s (fun _ => univ) (F i)}

private lemma full_field_meas (mN : Measurable N) :
    Measurable (fun p => fieldOf (N p) full) := by
  have m : Measurable (fun z : Counts × Bits => fieldOf z.1 z.2) :=
    Measurable.of_eval fun i => (stream_measurable i.2).eval
  exact m.comp (mN.prodMk measurable_const)

private lemma gate_meas (mN : Measurable N) {E : Set ClockField}
    (mE : MeasurableSet E) : MeasurableSet (gate N (fun _ => full) s E) :=
  ((restart_meas (fun _ => s)).comp (full_field_meas mN)) mE

lemma badGate_meas (mN : Measurable N) (mG : ∀ i, MeasurableSet (G i))
    (htests : ∀ i, TestList P N (fun _ => full) s i om c₀ K c h
      (lev i) (u i) (z i) (fun _ => univ) (F i)) :
    MeasurableSet (badGate N s G F) := by
  refine MeasurableSet.iUnion fun i => (gate_meas (s := s) mN (mG i)).inter ?_
  refine (full_field_meas mN) (show MeasurableSet (failed s (fun _ => univ) (F i)) from ?_)
  have e : failed s (fun _ => univ) (F i) = ⋃ l, F i l := by
    ext x
    simp only [failed, mem_ofPred_eq, mem_univ, true_and, mem_iUnion]
  rw [e]
  refine MeasurableSet.iUnion fun l => ?_
  obtain ⟨Y,mY,eY⟩ := ((htests i).1 l).2.2.1
  rw [eY]
  exact Cell.region_meas _ mY

private lemma sum_gate_le {H : ℤ → Set Ω} (mH : ∀ i, MeasurableSet (H i))
    (unique : ∀ᵐ p ∂P, ∀ i j, p ∈ H i → p ∈ H j → i = j) (W : Ω → ℝ≥0∞) :
    (∑' i, ∫⁻ p in H i, W p ∂P) ≤ ∫⁻ p, W p ∂P := by
  have hd : Pairwise (fun i j => AEDisjoint P (H i) (H j)) := by
    intro i j hij
    change P (H i ∩ H j) = 0
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [unique] with p hp h
    exact hij (hp i j h.1 h.2)
  rw [← lintegral_iUnion₀ (fun i => (mH i).nullMeasurableSet) hd]
  exact setLIntegral_le_lintegral _ _

/-- The hypothesis hred is the single-site conclusion of ReplayEstimate
applied to each site's own tests. The gate is retained on the right until
after the dyadic sum is exchanged with the sum over sites. -/
lemma bad_gate_sum [IsProbabilityMeasure P] (hp : PathMaxima) (hc : Clocks P N)
    (hst : s ≤ t) (hAB : Separated A B) (a : ℤ) (k : ℕ)
    (htests : ∀ i, TestList P N (fun _ => full) s i om c₀ K c h
      (lev i) (u i) (z i) (fun _ => univ) (F i))
    (hred : ∀ (i : ℤ) (U : Set ClockField), MeasurableSet U →
      let H := gate N (fun _ => full) s U
      let E := {p | fieldOf (N p) full ∈ failed s (fun _ => univ) (F i)}
      (∫⁻ p in H ∩ E, weight (N p) t A B a h k s ∂P) ≤
        ∑' j : ℕ, if h ≤ D * 2^j then
          ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-om))) *
            (∫⁻ p in H, weight (N p) t A B a (D * 2^j) k s ∂P) else 0) :
    ∃ E : Set Ω, MeasurableSet E ∧
      (∀ p, good (N p) → (p ∈ E ↔ ∃ i,
        opposite (priced (N p) t s A B a i) (priced (N p) t s A B a (i+1)) ∧
        fieldOf (N p) full ∈ failed s (fun _ => univ) (F i))) ∧
      (∫⁻ p in E, weight (N p) t A B a h k s ∂P) ≤
        ∑' j : ℕ, if h ≤ D * 2^j then
          ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-om))) *
            (∫⁻ p, weight (N p) t A B a (D * 2^j) k s ∂P) else 0 := by
  choose G mG hG using opposite_reader hp hst A B a
  let H := fun i => gate N (fun _ => full) s (G i)
  have mH (i : ℤ) : MeasurableSet (H i) := gate_meas hc.1 (mG i)
  have unique : ∀ᵐ p ∂P, ∀ i j, p ∈ H i → p ∈ H j → i = j := by
    filter_upwards [(depth_and_good hc).2] with p hn i j hi hj
    exact (arrivalMonge hp hn hst hAB).opposite_unique ((hG i _ hn).mp hi) ((hG j _ hn).mp hj)
  refine ⟨badGate N s G F, badGate_meas hc.1 mG htests, ?_, ?_⟩
  · intro p hn
    rw [badGate, mem_iUnion]
    exact exists_congr fun i => and_congr (hG i _ hn) Iff.rfl
  · unfold badGate
    refine (lintegral_iUnion_le _ _).trans
      ((tsum_le_tsum fun i => hred i (G i) (mG i)).trans ?_)
    rw [tsum_comm]
    refine tsum_le_tsum fun j => ?_
    by_cases hj : h ≤ D * 2^j
    · simp only [ite_eq_left hj, ENNReal.tsum_mul_left]
      exact mul_le_mul_right (sum_gate_le mH unique
        (fun p => weight (N p) t A B a (D * 2^j) k s)) _
    · simp [hj]

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical
open Cell (ClockField fieldOf)
open Cell.Competition (countsOf)
open Cell.BoxRedraw (redraw)
open Cell.Redraw (TestList failed gate)

/-- Apply the redraw hypothesis at the one switch read in the prefix.
On a contact with no failure the successful change can be any entry
in the prescribed menu. No measurable choice of entry is required. -/
lemma bad_menu {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hc : MarkedClocks 1 P N (fun _ => full))
    (hp : PathMaxima) (hs : ScoreMaxima) {s t : Time} (hst : s ≤ t)
    {A B : Sources} (hAB : Separated A B) (a : ℤ) (L : ℕ) (R : ℝ) (k : ℕ) (X : ℝ)
    {m d : ℕ} (S : ℤ → Set ℤ) (l v : Fin m → Time)
    (hlv : ∀ j, l j ≤ v j) (hvs : ∀ j, v j ≤ s)
    {ε : ℝ≥0∞} (hε₀ : ε ≠ 0) (hε : ε ≠ ∞)
    {om c₀ K c h J D c' : ℝ}
    {lev : ℤ → ℕ → ℕ} {u : ℤ → ℕ → Time} {z : ℤ → ℕ → ℤ}
    {F : ℤ → ℕ → Set ClockField}
    (htests : ∀ i, TestList P N (fun _ => full) s i om c₀ K c h
      (lev i) (u i) (z i) (fun _ => univ) (F i))
    (hred : ∀ (i : ℤ) (U : Set ClockField), MeasurableSet U →
      let H := gate N (fun _ => full) s U
      let E := {p | fieldOf (N p) full ∈ failed s (fun _ => univ) (F i)}
      (∫⁻ p in H ∩ E, weight (N p) t A B a h k s ∂P) ≤
        ∑' j : ℕ, if h ≤ D * 2^j then
          ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-om))) *
            (∫⁻ p in H, weight (N p) t A B a (D * 2^j) k s ∂P) else 0)
    (win : ∀ᵐ x ∂P, ∀ i : ℤ,
      opposite (priced (N x) t s A B a i) (priced (N x) t s A B a (i+1)) →
      (∀ y : ℤ, total (N x) t s A B a y ≤ total (N x) t s A B a i + (h : WithBot ℝ) ∧
        total (N x) t s A B a y ≤ total (N x) t s A B a (i+1) + (h : WithBot ℝ)) →
      fieldOf (N x) full ∉ failed s (fun _ => univ) (F i) →
      ∃ (j : Fin m) (b : ℤ), |b-i| ≤ (d : ℤ) ∧
        ε ≤ P {y | weight (N x) t A B a h k s ≤ charge (countsOf (redraw (S b) (l j) (v j)
          (fieldOf (N x) full) (fieldOf (N y) full))) t A B a L R k X (s : ℝ)}) :
    (∫⁻ p, weight (N p) t A B a h k s ∂P) ≤
      (ε⁻¹ * ((m : ℝ≥0∞) * ((2*d+1 : ℕ) : ℝ≥0∞))) *
        (∫⁻ p, charge (N p) t A B a L R k X (s : ℝ) ∂P) +
      ∑' j : ℕ, if h ≤ D * 2^j then
        ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-om))) *
          (∫⁻ p, weight (N p) t A B a (D * 2^j) k s ∂P) else 0 := by
  obtain ⟨E,mE,hE,hbad⟩ := bad_gate_sum hp hc.1 hst hAB a k htests hred
  let W := fun x => weight (N x) t A B a h k s
  change (∫⁻ p, W p ∂P) ≤ _
  rw [← lintegral_add_compl W mE, add_comm]
  refine add_le_add ?_ hbad
  rw [← lintegral_indicator mE.compl, mul_assoc ε⁻¹]
  refine le_trans (b := ε⁻¹ * (ε * ∫⁻ x, Eᶜ.indicator W x ∂P)) ?_ ?_
  · rw [ENNReal.inv_mul_cancel_left hε₀ hε]
  refine mul_le_mul_right (draw_menu hc hp hs hst hAB a L R k X
    (D := d) S l v hlv hvs hε (Eᶜ.indicator W) ?_) _
  filter_upwards [win,(depth_and_good hc.1).2] with x hx hn hpos
  have he : x ∈ Eᶜ := by
    by_contra hg
    exact hpos (indicator_of_notMem hg _)
  rw [indicator_of_mem he] at hpos ⊢
  have hcon : Contact (N x) t s A B a h := by
    by_contra hno
    unfold W weight at hpos
    rw [indicator_of_notMem (show s ∉ {r | Contact (N x) t r A B a h} from hno)] at hpos
    exact hpos rfl
  obtain ⟨i,hi,hu⟩ := hcon
  have hf : fieldOf (N x) full ∉ failed s (fun _ => univ) (F i) :=
    fun hf => he ((hE x hn).mpr ⟨i,hi,hf⟩)
  obtain ⟨j,b,hb,hp'⟩ := hx i hi hu hf
  exact ⟨j,b,i,hb,hi,hp'⟩

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
