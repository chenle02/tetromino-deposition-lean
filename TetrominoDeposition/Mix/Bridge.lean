/-
Le Chen. Proof of `StickyBridge`: the change of clock, and the scores of a diagram as largest
values over the paths of the sticky layer.
-/
module

public import TetrominoDeposition.Mix.BridgeNoise
public import TetrominoDeposition.Mix.BridgeFlow
public import TetrominoDeposition.Cell.FirstWinner
public import TetrominoDeposition.Cell.PassageClosure
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Bridge

open Graphical Cell
open Ages (Diagram)

universe v

/-! ### Change of clock -/

section Clock

variable {n : Counts} {w : Noise} {r : ℝ} (φ : Time ≃o Time)

lemma left_clock {A : Type*} [TopologicalSpace A] [T2Space A] {f : Time → A} (h : IsCadlag f)
    (t : Time) : leftLim (fun s => f (φ s)) t = leftLim f (φ t) := by
  rcases eq_zero_or_pos t with rfl | ht
  · rw [show φ 0 = 0 from φ.map_bot, leftLim_eq_of_isBot fun _ => zero_le,
      leftLim_eq_of_isBot fun _ => zero_le, show φ 0 = 0 from φ.map_bot]
  · have := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    exact leftLim_eq_of_tendsto ((h.tendsto_nhdsLT_leftLim (φ t)).comp (clock_left φ t))

lemma clock_pos {t : Time} : 0 < φ t ↔ 0 < t := by
  have h : φ 0 = 0 := φ.map_bot
  exact ⟨fun k => φ.lt_iff_lt.mp (h.symm ▸ k),fun k => h ▸ φ.lt_iff_lt.mpr k⟩

lemma ring_clock (h : ∀ i, IsCadlag (n i)) (i : ℤ) (t : Time) :
    ring (fun i s => n i (φ s)) i t ↔ ring n i (φ t) := by
  unfold ring
  rw [left_clock φ (h i), clock_pos]

lemma window_clock (e : Bool) (a t v : Time) :
    φ v ∈ window e (φ a) (φ t) ↔ v ∈ window e a t := by
  simp only [mem_window, φ.lt_iff_lt, φ.le_iff_le]

lemma top_clock (h : ∀ i, IsCadlag (w i)) (e : Bool) (t : Time) (i : ℤ) :
    topValue e (fun s => w i (φ s)) t = topValue e (w i) (φ t) := by
  cases e with
  | true => rfl
  | false => exact left_clock φ (h i) t

lemma route_clock (hn : ∀ i, IsCadlag (n i)) (hw : ∀ i, IsCadlag (w i)) {a t : Time} {e : Bool}
    {x y : ℤ} {c : List ℤ} {q : ℝ}
    (h : NoiseRoute r (fun i s => n i (φ s)) (fun i s => w i (φ s)) a e t x c y q) :
    NoiseRoute r n w (φ a) e (φ t) x c y q := by
  induction h with
  | @stop e t x no =>
    rw [top_clock φ hw]
    refine .stop fun v hv hr => no (φ.symm v) ?_ ((ring_clock φ hn _ _).mpr (by simpa using hr))
    exact (window_clock φ _ _ _ _).mp (by simpa using hv)
  | @step e t x u c rest y q hu hit last hc _ ih =>
    rw [top_clock φ hw]
    refine .step ((window_clock φ _ _ _ _).mpr hu) ((ring_clock φ hn _ _).mp hit)
      (fun v hv hr => ?_) hc ih
    have := last (φ.symm v) ((window_clock φ _ _ _ _).mp (by simpa using hv))
      ((ring_clock φ hn _ _).mpr (by simpa using hr))
    simpa using φ.monotone this

lemma route_iff (hn : ∀ i, IsCadlag (n i)) (hw : ∀ i, IsCadlag (w i)) {a t : Time} {e : Bool}
    {x y : ℤ} {c : List ℤ} {q : ℝ} :
    NoiseRoute r (fun i s => n i (φ s)) (fun i s => w i (φ s)) a e t x c y q ↔
      NoiseRoute r n w (φ a) e (φ t) x c y q := by
  refine ⟨route_clock φ hn hw,fun h => ?_⟩
  have := route_clock (n := fun i s => n i (φ s)) (w := fun i s => w i (φ s)) (r := r)
    (a := φ a) (t := φ t) (e := e) (x := x) (y := y) (c := c) (q := q) φ.symm
    (fun i => clock_cadlag (hn i) φ) (fun i => clock_cadlag (hw i) φ) (by simpa using h)
  simpa using this

lemma path_clock (hn : ∀ i, IsCadlag (n i)) {f : Profile ℝ} {h : ℤ → Time → ℝ}
    (hp : NoisePath r n w f h) :
    NoisePath r (fun i s => n i (φ s)) (fun i s => w i (φ s)) f fun i s => h i (φ s) := by
  intro i
  obtain ⟨h0,hc,hq,hs⟩ := hp i
  refine ⟨?_,clock_cadlag hc φ,fun s t hst => hq _ _ (φ.monotone hst),fun t ht hr => ?_⟩
  · change h i (φ 0) = _
    rw [show φ 0 = 0 from φ.map_bot, h0]
  · rw [left_clock φ hc, left_clock φ (hp (i-1)).2.1, left_clock φ (hp (i+1)).2.1]
    exact hs _ ((clock_pos φ).mpr ht) (by rwa [left_clock φ (hn i)] at hr)

end Clock

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- The drift per unit of physical time. -/
def slip : ℝ := X.drift * X.α

lemma slip_clock (s : Time) : slip X * clock X s = X.drift * s := by
  rw [clock_coe, slip, mul_assoc, mul_div_cancel₀ _ X.pos.ne']

lemma eClocks_eq (ω : Ω) :
    eClocks X ω = fun i s => stream true (X.N ω) (X.B ω) i (clock X s) := by
  funext i s
  exact congrArg _ (clock_eq X s)

lemma sNoise_eq (ω : Ω) :
    sNoise X ω = fun i s => plain X.d (slip X) (X.N ω) (X.B ω) i (clock X s) := by
  funext i s
  change _ = _ - slip X * clock X s
  rw [slip_clock, sNoise, clock_eq]

lemma d_pos : 0 < X.d := Real.sqrt_pos.mpr X.pos

lemma slab_val (a p : Time) :
    (X.slab a p).val = (clock X a, clock X (a + p)) := by
  have h : clock X (a + p) = clock X a + clock X p := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, clock_coe, clock_coe, clock_coe, NNReal.coe_add, add_div]
  rw [h, ← clock_eq, ← clock_eq]
  simp [Diagram.slab, moveWindow, initialWindow]

lemma plain_cadlag {n : Counts} (hn : regular n) (b : Bits) (d κ : ℝ) (i : ℤ) :
    IsCadlag (plain d κ n b i) := by
  have h := ((((decomposition n hn b).2 false).1 i).2.2.1).continuous_comp
    (g := fun k : ℕ => (k:ℝ)) continuous_of_discreteTopology
  exact h.continuous_comp₂ (continuous_const.mul NNReal.continuous_coe).isCadlag
    (φ := fun x y => d * x - y) (g := fun t : Time => κ * (t:ℝ)) (by fun_prop)

/-- Ends and rewards of the paths of the layer are those of the marked line. -/
lemma ends_iff {ω : Ω} (hn : regular (X.N ω)) (a p : Time) (x y : ℤ) (q : ℝ) :
    (∃ c, (c,x,q) ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) a (a + p) y) ↔
      ∃ z ∈ weightsAt (X.N ω) (marks (X.B ω)) (clock X a) (clock X (a + p)) x y,
        q = X.d * z - X.drift * p := by
  have hE i := (((decomposition _ hn (X.B ω)).2 true).1 i).2.2.1
  have hW := plain_cadlag hn (X.B ω) X.d (slip X)
  have hat : clock X a ≤ clock X (a + p) := (clock X).monotone le_self_add
  have hs : slip X * ((clock X (a + p) : ℝ) - clock X a) = X.drift * p := by
    rw [mul_sub, slip_clock, slip_clock, NNReal.coe_add]
    ring
  simp only [noiseRoutes, mem_ofPred_eq, eClocks_eq, sNoise_eq, route_iff (clock X) hE hW]
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨l,z,hl,hz⟩ := to_route hn hat (by simp) h
    exact ⟨z,⟨l,by simpa [window] using hl⟩,by rw [hz, hs]⟩
  · rintro ⟨z,⟨l,hl⟩,rfl⟩
    obtain ⟨c,h⟩ := to_noise (d := X.d) (κ := slip X) hn hl true _ (by simp [window]) hat (by simp)
    exact ⟨c,by rwa [hs] at h⟩

/-- Clauses three and four: scores are largest values over paths. -/
lemma score_sites {ω : Ω} (hn : good (X.N ω)) (a p : Time) (x y : ℤ) (u q : ℝ) :
    X.HasScore a p u x y ω q ↔ IsGreatest ((fun c => c.2.2 + u * ((x : ℝ) - y)) ''
      {c ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) a (a + p) y | c.2.1 = x}) q := by
  have hat : clock X a ≤ clock X (a + p) := (clock X).monotone le_self_add
  have hset : (fun c : List ℤ × ℤ × ℝ => c.2.2 + u * ((x : ℝ) - y)) ''
      {c ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) a (a + p) y | c.2.1 = x} =
      (fun z : ℤ => X.d * z - X.drift * p + u * ((x : ℝ) - y)) ''
        weightsAt (X.N ω) (marks (X.B ω)) (clock X a) (clock X (a + p)) x y := by
    ext v
    constructor
    · rintro ⟨⟨c,x',q⟩,⟨h,rfl⟩,rfl⟩
      obtain ⟨z,hz,rfl⟩ := (ends_iff X hn.1 a p _ y q).mp ⟨c,h⟩
      exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨c,h⟩ := (ends_iff X hn.1 a p x y _).mpr ⟨z,hz,rfl⟩
      exact ⟨_,⟨h,rfl⟩,rfl⟩
  have hle (z z' : ℤ) : X.d * z - X.drift * p + u * ((x : ℝ) - y) ≤
      X.d * z' - X.drift * p + u * ((x : ℝ) - y) ↔ z ≤ z' := by
    rw [add_le_add_iff_right, sub_le_sub_iff_right, mul_le_mul_iff_right₀ (d_pos X),
      Int.cast_le]
  rw [hset]
  unfold Diagram.HasScore
  simp only [slab_val]
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨h1,h2⟩ := (passage_coe hn hat).mp hk
    refine ⟨⟨k,h1,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (hle _ _).mpr (h2 hz)
  · rintro ⟨⟨k,h1,rfl⟩,h2⟩
    exact ⟨k,(passage_coe hn hat).mpr ⟨h1,fun z hz => (hle _ _).mp (h2 ⟨z,hz,rfl⟩)⟩,rfl⟩

lemma score_line {ω : Ω} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (a p : Time) (y : ℤ)
    (u : ℝ) : IsGreatest ((fun c => c.2.2 + u * ((c.2.1 : ℝ) - y)) ''
      noiseRoutes X.d (eClocks X ω) (sNoise X ω) a (a + p) y) (X.score a p u y ω) := by
  have hat : clock X a ≤ clock X (a + p) := (clock X).monotone le_self_add
  have h0 := (d_pos X).ne'
  have hpay (i k : ℤ) : X.d * pay .output (u / X.d) (i,k) - X.drift * p =
      X.d * k - X.drift * p + u * (((y + i : ℤ) : ℝ) - y) := by
    simp only [pay, EndFixed.start, EndFixed.finish]
    push_cast
    field_simp
    ring
  obtain ⟨⟨⟨i,k⟩,hk,hm⟩,hb⟩ := score_is_max (b := marks (X.B ω)) (side := .output) (z := y)
    (w := X.slab a p) (u := u / X.d) hn hd
  have hk' : passage (X.N ω) (marks (X.B ω)) (clock X a) (clock X (a + p)) (y + i) y = ↑k := by
    have := hk
    simp only [choices, mem_ofPred_eq, slab_val, EndFixed.start, EndFixed.finish] at this
    exact this
  constructor
  · obtain ⟨c,h⟩ := (ends_iff X hn.1 a p (y + i) y _).mpr
      ⟨k,((passage_coe hn hat).mp hk').1,rfl⟩
    refine ⟨_,h,?_⟩
    rw [Diagram.score, ← hm, hpay]
  · rintro _ ⟨⟨c,x,q⟩,h,rfl⟩
    obtain ⟨z,hz,rfl⟩ := (ends_iff X hn.1 a p x y q).mp ⟨c,h⟩
    have hne : passage (X.N ω) (marks (X.B ω)) (clock X a) (clock X (a + p)) x y ≠ ⊥ := by
      rw [ne_eq, passage_bot]
      exact (nonempty_of_mem hz).ne_empty
    obtain ⟨k',hk'⟩ := WithBot.ne_bot_iff_exists.mp hne
    have hz' := ((passage_coe hn hat).mp hk'.symm).2 hz
    have hc : (x - y,k') ∈ choices (X.N ω) (marks (X.B ω)) y (X.slab a p) .output := by
      simp only [choices, mem_ofPred_eq, slab_val, EndFixed.start, EndFixed.finish,
        add_sub_cancel]
      exact hk'.symm
    have hle := hb ⟨_,hc,rfl⟩
    have h1 := mul_le_mul_of_nonneg_left hle (d_pos X).le
    have h2 := hpay (x - y) k'
    rw [add_sub_cancel] at h2
    have h3 : X.d * (z : ℝ) ≤ X.d * k' :=
      mul_le_mul_of_nonneg_left (Int.cast_le.mpr hz') (d_pos X).le
    change X.d * z - X.drift * p + u * ((x : ℝ) - y) ≤ X.score a p u y ω
    unfold Diagram.score
    linarith

/-- The marked line of a diagram is the sticky layer. -/
theorem stickyBridge : StickyBridge.{v} := by
  intro Ω _ X
  refine ⟨noise_law X,?_⟩
  filter_upwards [search_event X.clocks.1] with ω hω
  obtain ⟨hn,hd⟩ := hω
  refine ⟨fun f => ?_,fun a p y u => ⟨score_line X hn hd a p y u,
    fun x q => score_sites X hn a p x y u q⟩⟩
  have hE i := (((decomposition _ hn.1 (X.B ω)).2 true).1 i).2.2.1
  have h := path_clock (clock X) hE (flow_path hn (X.B ω) (d_pos X) (slip X) f)
  rw [eClocks_eq, sNoise_eq]
  convert h using 3 with y s
  rw [slip_clock, Diagram.evolve, clock_eq]

end TetrominoDeposition.Mix.Bridge
