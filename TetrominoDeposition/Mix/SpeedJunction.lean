/-
Le Chen. `UniformJunction`: E:power-junction in sticky units, for every maximizing split.
Book, Step 1 of L:power-join-deficit. The geometry of the speed is the library's
(Cell/JunctionTests, Cell/JunctionScale), read at v = X.speed.
-/
module

public import TetrominoDeposition.Mix.SpeedTarget
public import TetrominoDeposition.Mix.SpeedModel
public import TetrominoDeposition.Cell.JunctionClosure
public import TetrominoDeposition.Ages.SlabCut
public import TetrominoDeposition.Ages.SpeedInputSpread

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Cell.Junction Graphical

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {h : TailParameters}
  {a q R A T d u ν p Z w : ℝ} {x : ℤ}

variable (X) in
/-- The centred score of duration t ending at the site zero. -/
def scoreDev (s t w : ℝ) (ω : S) : ℝ := X.score s t w 0 ω - t * X.speed w

lemma dev_law (s t w : ℝ) : IdentDistrib (scoreDev X s t w) (scoreDev X 0 t w) X.law X.law :=
  (X.score_law Speed.lineInput s t w 0).comp
    (show Measurable (fun z : ℝ => z - t * X.speed w) by fun_prop)

/-- The mean size of a centred score is at most 13 scales. -/
lemma dev_mean (hh : h.Valid) (hq : 8 ≤ q) (ht : 1 ≤ T) (hu : |u| < a)
    (hk : h.K ∈ Usable X h a q) :
    Integrable (fun ω => |scoreDev X 0 T u ω|) X.law ∧
      (∫ ω, |scoreDev X 0 T u ω| ∂X.law) ≤ 13 * heightScale h X.speed a u T 1 := by
  obtain ⟨hv,-,hs,-⟩ := sticky_speed X
  have he := fun y => (hs y).1
  have hi : Integrable (scoreDev X 0 T u) X.law :=
    (SpeedInputProof.score_int X 0 T u 0).sub (integrable_const _)
  have hh' := smallSetMoment h hh _ hv he a u T q ((abs_nonneg _).trans_lt hu)
    hu ht hq S X.law (scoreDev X 0 T u) hi.aemeasurable (hk.2 T ht u hu 0)
  obtain ⟨_,hj,hs'⟩ := hh'.2 0 (.inl rfl)
  have hp : 0 < heightScale h X.speed a u T 1 := zero_lt_one.trans_le
    (root_exists (envelope_controlled hh hv he hu ht) (le_refl 1)).1
  simp only [sub_zero] at hj
  exact ⟨hi.abs,Junction.first hi hp hj (by simpa [effectiveMass] using hs' 1 le_rfl univ)⟩

variable (X) in
/-- The error of the junction: half a scale, the whole score, and the last piece at the test
slopes. -/
def splitBudget (a u Z d T : ℝ) (ω : S) : ℝ :=
  Z/2 + |scoreDev X 0 (d+T) u ω| + ∑ w ∈ tests X.speed a u T Z, |scoreDev X d T w ω|

lemma split_expected (ho : RangeOrder h q R A) (ht : 1 ≤ T) (hd₀ : 0 ≤ d) (hd : d ≤ T)
    (hu : |u| < a) (hk : h.K ∈ Usable X h a q) (hn : supportedAt X.speed u ν) :
    let Z := heightScale h X.speed a u T 1
    Integrable (splitBudget X a u Z d T) X.law ∧
      (∫ ω, splitBudget X a u Z d T ω ∂X.law) ≤ 651 * Z := by
  intro Z
  obtain ⟨hv,-,hsym,-⟩ := sticky_speed X
  have he := fun y => (hsym y).1
  have hq : 8 ≤ q := by linarith only [ho.moment]
  have hs : 0 < Z := zero_lt_one.trans_le
    (root_exists (envelope_controlled ho.valid hv he hu ht) (le_refl 1)).1
  have hw (w : ℝ) (hi : w ∈ tests X.speed a u T Z) :
      Integrable (fun ω => |scoreDev X d T w ω|) X.law ∧
        (∫ ω, |scoreDev X d T w ω| ∂X.law) ≤ 208 * Z := by
    have hw := test_slopes hv he hu (zero_lt_one.trans_le ht) hs ho.ratio hn hi
    have hl := (dev_law (X := X) d T w).comp (show Measurable (fun z : ℝ => |z|) by fun_prop)
    obtain ⟨hi',he'⟩ := dev_mean ho.valid hq ht hw.1 hk
    refine ⟨hl.integrable_iff.mpr hi',hl.integral_eq.trans_le (he'.trans ?_)⟩
    have hy : heightScale h X.speed a w T 1 ≤ 16 * Z := test_height ho hv he hu ht hw
    linarith only [hy]
  have hu' : (∫ ω, ∑ w ∈ tests X.speed a u T Z, |scoreDev X d T w ω| ∂X.law) ≤ 624 * Z := by
    rw [integral_finsetSum _ fun w hi => (hw w hi).1]
    calc
      _ ≤ ∑ _w ∈ tests X.speed a u T Z, 208 * Z := Finset.sum_le_sum fun w hx => (hw w hx).2
      _ = ((tests X.speed a u T Z).card : ℝ) * (208 * Z) := by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ 3 * (208 * Z) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast tests_card X.speed a u T Z) (by positivity)
      _ = _ := by ring
  have hy : heightScale h X.speed a u (d+T) 1 ≤ 2 * Z :=
    whole_height ho.valid hv he hu ht (by linarith) (by linarith)
  obtain ⟨hj,hb⟩ := dev_mean (X := X) ho.valid hq (show 1 ≤ d+T by linarith) hu hk
  have hc := integrable_const (μ := X.law) (Z/2)
  have hz : Integrable (fun ω => Z/2 + |scoreDev X 0 (d+T) u ω|) X.law := hc.add hj
  have hf := integrable_finsetSum _ fun w hi => (hw w hi).1
  refine ⟨hz.add hf,?_⟩
  have e : (∫ ω, splitBudget X a u Z d T ω ∂X.law) = Z/2 +
      (∫ ω, |scoreDev X 0 (d+T) u ω| ∂X.law) +
        ∫ ω, ∑ w ∈ tests X.speed a u T Z, |scoreDev X d T w ω| ∂X.law := by
    unfold splitBudget
    rw [integral_add hz hf,integral_add hc hj,integral_const,probReal_univ,one_smul]
  rw [e]
  linarith only [hs,hy,hb,hu']

/-- A maximizing path cut at age d. -/
lemma split_exists {ω : S} (hn : good (X.N ω)) (hx : exactDepth (X.N ω)) (hd : 0 ≤ d)
    (hT : 0 ≤ T) (u : ℝ) : ∃ x p, Split X u d T x p ω := by
  obtain ⟨y,hy⟩ := Diagram.score_winner (X := X) hn hx 0 (d+T) u 0
  obtain ⟨x,q,p,hq,hp,he⟩ := hy.cut hn le_rfl hd hT
  rw [zero_add] at hp
  refine ⟨x,p,hp,le_antisymm (he.trans_le (add_le_add_left (hq.le_score hn hx) p)) ?_⟩
  obtain ⟨z,hz⟩ := Diagram.score_winner (X := X) hn hx 0 d u x
  obtain ⟨Q,hQ,hb⟩ := hz.join (by rwa [zero_add]) hn le_rfl hd hT
  exact hb.trans (hQ.le_score hn hx)

lemma split_point {ω : S} (hn : good (X.N ω)) (hx : exactDepth (X.N ω)) (hu : |u| < a)
    (hT : 0 < T) (hZ : 0 < Z) (hs : supportedAt X.speed u ν) (hw : Split X u d T x p ω) :
    p ≤ X.score d T u 0 ω ∧ Z/2 * (|(x:ℝ) - ν*T| / width X.speed a T u Z) ≤
      splitBudget X a u Z d T ω + X.score 0 d u x ω - d * X.speed u := by
  obtain ⟨hv,-,hsym,-⟩ := sticky_speed X
  refine ⟨hw.1.le_score hn hx,?_⟩
  let E := ∑ w ∈ tests X.speed a u T Z, |scoreDev X d T w ω|
  have hl (w : ℝ) (hi : w ∈ tests X.speed a u T Z) :
      tiltGain X.speed u w T x ≤ E + T * X.speed u - p := by
    have hy : scoreDev X d T w ω ≤ E := (le_abs_self _).trans (Finset.single_le_sum
      (f := fun z => |scoreDev X d T z ω|) (fun _ _ => abs_nonneg _) hi)
    have hz := (hw.1.tilt w).le_score hn hx
    rw [Int.cast_zero,sub_zero] at hz
    unfold tiltGain
    unfold scoreDev at hy
    linarith only [hy,hz]
  have hr := distance hv (fun y => (hsym y).1) hu hT hZ hs hl
  have hf := hw.2
  have hb : -(X.score 0 (d+T) u 0 ω - (d+T) * X.speed u) ≤ |scoreDev X 0 (d+T) u ω| :=
    neg_le_abs _
  change _ ≤ Z/2 + |scoreDev X 0 (d+T) u ω| + E + X.score 0 d u x ω - d * X.speed u
  linarith only [hf,hb,hr]

/-- **Part C of unit F3: E:power-junction.** -/
theorem uniformJunction : UniformJunction.{v} := by
  refine ⟨651,by norm_num,2040000,fun H hH => ?_⟩
  intro S _ X a K ζ hz hz' h hk u ν hu hn T d ht hd₀ hd Z W
  have ho := range_order (X := (H:ℝ)) (by exact_mod_cast hH) hk.1 hz hz'
  obtain ⟨hv,-,hsym,-⟩ := sticky_speed X
  have hs : 0 < Z := zero_lt_one.trans_le
    (root_exists (envelope_controlled ho.valid hv (fun y => (hsym y).1) hu ht) (le_refl 1)).1
  obtain ⟨hj,hb⟩ := split_expected ho ht hd₀ hd hu hk hn
  refine ⟨X.score_law Speed.lineInput d T u 0,splitBudget X a u Z d T,hj,hb,?_⟩
  filter_upwards [search_event X.clocks.1] with ω hω
  refine ⟨?_,split_exists hω.1 hω.2 hd₀ (by linarith) u,fun _ _ hw =>
    split_point hω.1 hω.2 hu (by linarith) hs hn hw⟩
  exact add_nonneg (add_nonneg (by positivity) (abs_nonneg _))
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

end TetrominoDeposition.Mix
