/-
Le Chen. Proof of L:power-ranges: the tests of one partition on
the clocks, and their return to sticky units. Book, Chapter 14, proof of L:power-ranges.
-/
module

public import TetrominoDeposition.Mix.MedianDyadic
public import TetrominoDeposition.Cell.ExceptionalSet

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

/-- `Units.control_units` in the other direction. -/
lemma Units.control_back {d κ : ℝ} (hd : 0 < d) {n : Counts} {m : Marks} {g : ℝ → ℝ}
    (hg : Continuous g) {a u ν C A R S W W₀ : ℝ} (ha : 0 ≤ a) {L s : Time} {j : ℕ}
    (h : partitionControl n m (back d κ g) (a / d) (u / d) ν C A R (S / d) W W₀ L s j) :
    control d κ n m g a u ν C A R S W W₀ L s j := by
  intro x k hk
  obtain ⟨e,h1,h2⟩ := h x k hk
  refine ⟨e,h1,fun i hi => ?_⟩
  obtain ⟨h3,h4,h5,h6,h7⟩ := h2 i hi
  rw [loss_units hd hg ha] at h6 h7
  refine ⟨h3,h4,h5,?_,?_⟩
  · rw [← mul_div_assoc] at h6
    exact (div_le_div_iff_of_pos_right hd).mp h6
  · have h8 := mul_le_mul_of_nonneg_left h7 hd.le
    simp only [piecePay, back, mul_div_cancel₀ _ hd.ne'] at h8
    field_simp at h8
    linarith

variable {S : Type*} [MeasurableSpace S] {X : Diagram S} {a u w s e : ℝ}

lemma gear_allowed (hs : 0 ≤ s) (a w e : ℝ) :
    allowed (gear X) (a/X.d) (X.physical s) (w/X.d) (e/X.d) = allowed X.speed a s w e := by
  have hd := unit_pos X
  have key (x Y : ℝ) : (x/X.d-w/X.d)*Y ≤
      (X.physical s:ℝ)*(gear X (x/X.d)-gear X (w/X.d))+e/X.d ↔
        (x-w)*Y ≤ s*(X.speed x-X.speed w)+e := by
    rw [mul_sub, gear_mul X hs, gear_mul X hs, ← sub_div, ← sub_div, ← add_div, div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right hd]
    constructor <;> intro h <;> linarith
  ext Y
  constructor
  · intro h x hx
    exact (key x Y).mp (h (x/X.d) ⟨by rw [← neg_div]; exact div_le_div_of_nonneg_right hx.1 hd.le,
      div_le_div_of_nonneg_right hx.2 hd.le⟩)
  · intro h x hx
    have := (key (x*X.d) Y).mpr (h (x*X.d) ⟨?_,(le_div_iff₀ hd).mp hx.2⟩)
    · rwa [mul_div_cancel_right₀ _ hd.ne'] at this
    · have := hx.1
      rwa [← neg_div, div_le_iff₀ hd] at this

lemma gear_width (hs : 0 ≤ s) (a w e : ℝ) :
    width (gear X) (a/X.d) (X.physical s) (w/X.d) (e/X.d) = width X.speed a s w e := by
  rw [width, gear_allowed hs, width]

lemma gear_gain (hs : 0 ≤ s) (u w Y : ℝ) :
    tiltGain (gear X) (u/X.d) (w/X.d) (X.physical s) Y = tiltGain X.speed u w s Y/X.d := by
  rw [tiltGain, mul_sub, gear_mul X hs, gear_mul X hs, tiltGain]
  ring

lemma unit_le_one : X.d ≤ 1 := Real.sqrt_le_one.mpr X.α.2.2

lemma edge_units {R : ℝ} (hR : 1 ≤ R) (h : edgeDist a u ≤ R*edgeDist a w) :
    edgeDist (a/X.d) (u/X.d) ≤ R*edgeDist (a/X.d) (w/X.d) := by
  have hd := unit_pos X
  have h1 : X.d ≤ 1 := unit_le_one
  have e (x : ℝ) : edgeDist (a/X.d) (x/X.d) = min 1 ((a-|x|)/X.d) := by
    rw [edgeDist, abs_div, abs_of_pos hd, sub_div]
  rw [e, e]
  rcases le_total 1 ((a-|w|)/X.d) with h2 | h2
  · rw [min_eq_left h2, mul_one]
    exact (min_le_left _ _).trans hR
  rw [min_eq_right h2, ← mul_div_assoc, le_div_iff₀ hd]
  have h3 : min 1 (a-|u|) ≤ R*(a-|w|) :=
    h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (zero_le_one.trans hR))
  refine le_trans ?_ h3
  refine le_min ?_ ?_
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.le).trans (by linarith)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le).trans_eq
      (div_mul_cancel₀ _ hd.ne')

/-- The list of slopes, on the clocks. -/
lemma gear_tests {h R : ℝ} {F : Finset ℝ} (hs : 0 ≤ s) (hR : 1 ≤ R)
    (hF : RangeTests X.speed a u s h R F) :
    RangeTests (gear X) (a/X.d) (u/X.d) (X.physical s) (h/X.d) R (F.image (· / X.d)) := by
  have hd := unit_pos X
  refine ⟨Finset.mem_image_of_mem _ hF.own,
    (Nat.cast_le.mpr Finset.card_image_le).trans hF.card,?_,?_⟩
  · intro w hw
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h1,h2,h3⟩ := hF.slopes y hy
    refine ⟨by rw [abs_div, abs_of_pos hd]; exact div_lt_div_of_pos_right h1 hd,
      edge_units (one_le_pow₀ hR) h2,?_⟩
    rw [gear_width hs, gear_width hs]
    exact h3
  · intro k hk hk' Y hY
    rw [← mul_div_assoc, gear_allowed hs]
    refine hF.detect k hk hk' Y fun w hw => ?_
    have := hY _ (Finset.mem_image_of_mem _ hw)
    rw [gear_gain hs] at this
    have h1 : (k:ℝ)*(h/X.d)-h/X.d/4 = (k*h-h/4)/X.d := by ring
    rw [h1] at this
    exact (div_lt_div_iff_of_pos_right hd).mp this

lemma gear_support {ν : ℝ} (h : supportedAt X.speed u ν) :
    supportedAt (gear X) (u/X.d) (X.α*ν) := by
  have hd := unit_pos X
  have hp : (0:ℝ) < X.α := X.pos
  have h2 : X.d*X.d = X.α := Real.mul_self_sqrt hp.le
  intro w
  have h1 := mul_le_mul_of_nonneg_left (h (X.d*w)) hp.le
  simp only [gear, Units.back, mul_div_cancel₀ _ hd.ne']
  have e : X.α*ν*(w-u/X.d) = X.α*(ν*(X.d*w-u))/X.d := by field_simp
  rw [e, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

lemma support_one {ν : ℝ} (h : supportedAt X.speed u ν) : |ν| ≤ 1 := by
  obtain ⟨-,hl,-,-⟩ := sticky_speed X
  have h1 := h (u+1)
  have h2 := h (u-1)
  have h3 := abs_le.mp (hl (u+1) u)
  have h4 := abs_le.mp (hl (u-1) u)
  norm_num at h3 h4
  exact abs_le.mpr ⟨by linarith [h4.2],by linarith [h3.2]⟩

variable {H : TailParameters} {T R A r q L D₀ h C D V ν : ℝ}

lemma clock_grid_time (hL : 0 ≤ L) (j : ℕ) :
    Chord.gridTime (X.physical L) j = X.physical (j*L) := by
  apply NNReal.coe_injective
  rw [physical_cast X (by positivity)]
  simp only [Chord.gridTime, NNReal.coe_mul, NNReal.coe_natCast, physical_cast X hL]
  ring

/-- The lower test of the whole partition. -/
lemma clock_lower (hf : RangeFrame H X.speed a u T R A r q L D₀ h) (hC : 1 ≤ C)
    (hk : H.K ∈ Usable X H a q) {j : ℕ} (hj : 0 < j) :
    X.law.real {ω | ¬lowerGrid (X.N ω) (marks (X.B ω)) (gear X) (u/X.d) (h/X.d) (4096*A*C)
      (X.physical L) j} ≤ stripBudget R r q := by
  have hd := unit_pos X
  have hp : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hL := zero_lt_one.trans_le hf.duration
  have hh := (tp_pos hf.time _).trans_le hf.height
  have hA := zero_lt_one.trans_le hf.ord.big
  have he : 0 < (j:ℝ)*(A*h) := by positivity
  have hu := hk.2 (j*L) (one_le_mul_of_one_le_of_one_le hp hf.duration) u hf.slope 0 _ he
  refine (measureReal_mono ?_).trans (hu.trans (lower_budget hf hp))
  intro ω hω
  have h₁ := lt_of_not_ge (show ¬ _ ≤ _ from hω)
  rw [clock_grid_time hL.le, gear_mul X (by positivity : 0 ≤ (j:ℝ)*L)] at h₁
  have hz := congrFun (score_zero X (j*L) u 0) ω
  change X.score 0 (j*L) u 0 ω = X.d*lineScore (X.N ω) (marks (X.B ω)) 0
    (initialWindow (X.physical (j*L))) .output (u/X.d) - X.drift*(j*L) at hz
  rw [lt_div_iff₀ hd] at h₁
  change (j:ℝ)*(A*h) < |X.score 0 (j*L) u 0 ω-(j*L)*X.speed u|
  refine lt_of_lt_of_le ?_ (neg_le_abs _)
  have h2 : (j:ℝ)*(4096*A*C*(h/X.d))*X.d = 4096*C*(j*(A*h)) := by field_simp
  have h3 : (j:ℝ)*(A*h) ≤ C*(j*(A*h)) := le_mul_of_one_le_left he.le hC
  nlinarith

/-- One exceptional set for all maximizing paths of one partition. -/
theorem clock_ranges (hf : RangeFrame H X.speed a u T R A r q L D₀ h)
    (hS : StickyLaw X H a T q C D) (hk : H.K ∈ Usable X H a q)
    (hg : 1000*(4096*A*C^3) ≤ R) (hν : supportedAt X.speed u ν)
    (hV : ∀ w, |w| < a → X.speed w ≤ V) (hV0 : 0 ≤ V) (hT : 8 + 4*V ≤ tp T 248)
    (hq : 2*Real.exp (5 - tp T 248/4) ≤ T^(-15*q)) {j : ℕ} (hj : 0 < j) (hj' : (j:ℝ) ≤ 2*R) :
    ∃ F : Set S, MeasurableSet F ∧ X.law.real F ≤ R^(-(12000:ℝ))*r^(-q) ∧
      ∀ ω ∉ F, Ranged X a u ν (135168*C^3) A R h (width X.speed a L u h) D₀ L j ω := by
  have ho := hf.ord
  have hd := unit_pos X
  have hα : (0:ℝ) < X.α := X.pos
  have hL := zero_lt_one.trans_le hf.duration
  have hh := (tp_pos hf.time _).trans_le hf.height
  have ha := (abs_nonneg u).trans_lt hf.slope
  have hC3 : 1 ≤ C^3 := one_le_pow₀ hS.one
  have hB : 1 ≤ 4096*A*C^3 :=
    one_le_mul_of_one_le_of_one_le (by linarith only [ho.big]) hC3
  obtain ⟨f,hF⟩ := range_tests hf.convex hf.even hf.slope hL hh ho.ratio hν
  let f' := f.image (· / X.d)
  have hF' := gear_tests (X := X) hL.le ho.period hF
  have hback : gear X = velocity X.law X.N (marks ∘ X.B) := back_speed X
  have hpL0 : (0:ℝ) < X.physical L := by rw [physical_cast X hL.le]; positivity
  have hI : GridInputs (gear X) (a/X.d) (u/X.d) (X.α*ν) R D₀ (h/X.d) (4096*A*C^3)
      (X.physical L) j f' := by
    refine ⟨hback ▸ cell_convex X.clocks,hback ▸ cell_even X.clocks,?_,hpL0,gear_support hν,hF',
      div_pos hh hd,hB,hg,hj',zero_lt_one.trans_le hf.bigD,?_,?_⟩
    · rw [abs_div, abs_of_pos hd]
      exact div_lt_div_of_pos_right hf.slope hd
    · rw [gear_width hL.le]; exact hf.widthLo
    · rw [gear_width hL.le]; exact hf.widthHi
  have hν' : |X.α*ν| ≤ X.α := by
    rw [abs_mul, abs_of_pos hα]
    exact mul_le_of_le_one_right hα.le (support_one hν)
  let G := fun i : ℕ => fun w => intervalFailure X.N X.B (gear X)
    (Chord.gridTime (X.physical L) j) (X.α*ν) (R^8*D₀) (w/X.d) (C^3*(A*h)/X.d)
    (Chord.gridTime (X.physical L) i) (X.physical L)
  have h₁ (i : ℕ) : X.law.real (⋃ w ∈ f, G i w) ≤ f.card*(8*stripBudget R r q) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun w hw => clock_interval hf hS (hF.slopes w hw) hν'
      (hV w (hF.slopes w hw).1) hV0 hT hq _ _
  have h₂ : X.law.real (⋃ i ∈ Finset.range j, ⋃ w ∈ f, G i w) ≤
      j*(f.card*(8*stripBudget R r q)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => h₁ i)).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  let Q := {ω | ¬Ranged X a u ν (135168*C^3) A R h (width X.speed a L u h) D₀ L j ω}
  refine ⟨toMeasurable X.law Q,measurableSet_toMeasurable _ _,?_,
    fun ω hω => not_not.mp (fun h => hω (subset_toMeasurable X.law Q (show ω ∈ Q from h)))⟩
  have he : X.law.real (toMeasurable X.law Q) = X.law.real Q :=
    congrArg ENNReal.toReal (measure_toMeasurable Q)
  rw [he]
  have hl := clock_lower hf hC3 hk hj
  refine (real_event_le ?_).trans (((measureReal_union_le _ _).trans
    (add_le_add h₂ hl)).trans (grid_probability ho.ratio hf.level hj' hF.card q))
  filter_upwards [search_event X.clocks.1] with ω hn hω
  by_contra hbad
  obtain ⟨ht,hl'⟩ := not_or.mp hbad
  refine hω ?_
  have hpre : prefixTests (X.N ω) (marks (X.B ω)) (gear X) (X.α*ν) R D₀ (h/X.d) (4096*A*C^3)
      (X.physical L) j f' := by
    intro i hi w hw Z hz x l hx hxl hl
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    have hn : ω ∉ G i y :=
      fun hw' => ht (mem_biUnion (Finset.mem_range.mpr hi) (mem_biUnion hy hw'))
    have he := (not_not.mp hn : allDistances _ _ _ _ _ _ _ _ _ _) Z hz |>.inner x l hx hxl hl
    exact he.raise (le_of_eq (by unfold spatialAllowance; ring))
  have hc := control_grid hn.2 hI (not_not.mp hl') hpre
    (show 33*(4096*A*C^3) ≤ 135168*C^3*A by linarith)
  rw [gear_width hL.le] at hc
  exact Units.control_back hd (gear_cont X) ha.le hc

end TetrominoDeposition.Mix
