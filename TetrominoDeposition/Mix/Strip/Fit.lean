/-
Le Chen. L:mix-a71: the cost comparison of L:mix-cost as a readable
event. The comparison is tested at countably many layers of a slab, placed relative to its
start, so that the tests move with the launches. They give the comparison at all layers with a
slightly larger constant. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Strip.Units
public import TetrominoDeposition.Mix.Interior.Slide
public import TetrominoDeposition.Shells.Costs.SlabEvent
import TetrominoDeposition.Shells.HistoryJoin.Slide
import TetrominoDeposition.Shells.Costs.Steep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace TetrominoDeposition.Mix.Strip

open Cell (AxisZ)
open Shells
open Shells.Costs
open Shells.Diameter (Region Visible)
open Shells.PanelShift (slide slide_before slide_after slide_undo slide_le)
open Shells.HistoryJoin (slide_layer slide_connected)

variable {κ : Const}

namespace Units

variable (U : Units κ)

/-- The scale and the shape depend continuously on the age. -/
structure Steady : Prop where
  scale : Continuous U.A
  shape : ∀ x h : ℝ, 0 < h → ContinuousAt (fun h => U.Φ h x) h

/-- The shape in launches, as a function of the physical duration. -/
def form : Variables.Shape := ⟨U.α*U.q,0,fun h x => U.Φ (U.α*h) x/U.d,0,0,0⟩

/-- The comparison for one pair of layers, in launches. The cone is twice the cone of `Comparison`,
which leaves room for a change of the layers. -/
def Fit (ε C : ℝ) (k : ℕ) (T y u : ℝ) (c e : Layer) (i j : ℤ) (X : AxisZ) : Prop :=
  let h := U.α*(time e-time c)
  let V := U.allowance T y u h i j
  PairFit X U.v U.form ε 1 (C*U.A h/U.d*V^k) (C*V^k/U.α) c e i j

/-- The comparison at all tested layers of the slab [a, a + T]. -/
def Fits (ε C : ℝ) (k : ℕ) (T y u a : ℝ) (X : AxisZ) : Prop :=
  ∀ c e : {c | Tested 0 T c}, ∀ i j : ℤ, time c.1 < time e.1 →
    U.Fit ε C k T y u (slide a c.1) (slide a e.1) i j X

end Units

lemma time_slide (r : ℝ) (c : Layer) : time (slide r c) = time c+r := rfl

lemma slide_twice (r s : ℝ) (c : Layer) : slide r (slide s c) = slide (s+r) c := by
  simp only [slide,time,ofLex_toLex,add_assoc]

variable {U : Units κ} {ε C T y u : ℝ} {k : ℕ}

lemma fits_visible (a : ℝ) : ∃ A, Reads (U.Fits ε C k T y u a) A := by
  have : Countable {c | Tested 0 T c} := (tested_countable 0 T).to_subtype
  change Visible (id : AxisZ → AxisZ) _
  exact Visible.all fun c => Visible.all fun e => Visible.all fun i => Visible.all fun j =>
    (Visible.const _).imp (pair_visible U.v ε 1 _ _ U.form (slide a c.1) (slide a e.1) i j)

lemma tested_mem (hT : 0 ≤ T) (a : ℝ) {c : Layer} (h : Tested 0 T c) :
    a ≤ time (slide a c) ∧ time (slide a c) ≤ a+T := by
  have := h.mem hT
  rw [time_slide]
  constructor <;> linarith

/-- The tests read the launches of the closed slab. -/
lemma fits_agree (hT : 0 ≤ T) {a : ℝ} {X Y : AxisZ}
    (h : ∀ t ∈ Icc a (a+T), ∀ z, Launch X t z ↔ Launch Y t z) (hf : U.Fits ε C k T y u a X) :
    U.Fits ε C k T y u a Y := fun c e i j ht =>
  pair_agree h (tested_mem hT a c.2).1 (tested_mem hT a e.2).2 (hf c e i j ht)

/-- The tests move with the launches. -/
lemma fits_move (hT : 0 ≤ T) {a r : ℝ} {X Y : AxisZ} (h : Interior.Follows a T r X Y)
    (hf : U.Fits ε C k T y u a X) : U.Fits ε C k T y u (a+r) Y := by
  intro c e i j ht
  have hc := tested_mem hT a c.2
  have he := tested_mem hT a e.2
  have ec := slide_twice r a c.1
  have ee := slide_twice r a e.1
  have key := hf c e i j ht
  have ed : time (slide (a+r) e.1)-time (slide (a+r) c.1) =
      time (slide a e.1)-time (slide a c.1) := by
    simp only [time_slide]
    ring
  unfold Units.Fit at key ⊢
  rw [ed]
  constructor
  · intro p hp
    rw [ed]
    obtain ⟨hp,hs,hl⟩ := hp
    have hb := h.back
    have hj : Connected Y U.v (slide (a+r) c.1) (slide (a+r) e.1) i j (p.cost U.v) :=
      ⟨p,hp,hs,hl,le_rfl⟩
    have := slide_connected (r := -r) (l := a+r) (m := a+r+T) hb
      (by have := hc.1; simp only [time_slide] at this ⊢; linarith)
      (by have := he.2; simp only [time_slide] at this ⊢; linarith) hj
    rw [slide_twice,slide_twice,add_neg_cancel_right] at this
    obtain ⟨p',hp',hs',hl',hc'⟩ := this
    exact (key.1 p' ⟨hp',hs',hl'⟩).trans hc'
  · rw [ed]
    intro h1 h2
    have := slide_connected (r := r) (l := a) (m := a+T) h hc.1 he.2 (key.2 h1 h2)
    rwa [ec,ee] at this

lemma fits_iff (hT : 0 ≤ T) {a r : ℝ} {X Y : AxisZ} (h : Interior.Follows a T r X Y) :
    U.Fits ε C k T y u a X ↔ U.Fits ε C k T y u (a+r) Y := by
  refine ⟨fits_move hT h,fun hY => ?_⟩
  have := fits_move hT h.back hY
  rwa [add_neg_cancel_right] at this

lemma allowance_one (hT : 0 ≤ T) (hu : 1 ≤ u) (h : ℝ) (i j : ℤ) :
    1 ≤ U.allowance T y u h i j := by
  have hW := U.W_pos T
  have h1 : 0 ≤ U.α*T/max 1 h :=
    div_nonneg (mul_nonneg U.α_pos.le hT) (zero_le_one.trans (le_max_left _ _))
  have h2 : 0 ≤ min |(i:ℝ)-y| |(j:ℝ)-y|/U.S.W T := by positivity
  have := Real.log_nonneg (show 1 ≤ 2+U.α*T/max 1 h by linarith)
  have := Real.log_nonneg (show 1 ≤ 2+min |(i:ℝ)-y| |(j:ℝ)-y|/U.S.W T by linarith)
  unfold Units.allowance
  linarith

lemma allowance_steady (hT : 0 ≤ T) (h : ℝ) (i j : ℤ) :
    ContinuousAt (fun h => U.allowance T y u (U.α*h) i j) h := by
  have h₁ : ∀ h : ℝ, 0 < max 1 (U.α*h) := fun h => lt_max_of_lt_left one_pos
  have hc : Continuous fun h : ℝ => max 1 (U.α*h) :=
    continuous_const.max (continuous_const.mul continuous_id)
  unfold Units.allowance
  refine (ContinuousAt.add continuousAt_const (ContinuousAt.log ?_ ?_)).add continuousAt_const
  · exact continuousAt_const.add (continuousAt_const.div hc.continuousAt (h₁ h).ne')
  · have := div_nonneg (mul_nonneg U.α_pos.le hT) (h₁ h).le
    linarith only [this]

/-- Tested layers just outside a pair of layers of the slab [a, a + T]. -/
lemma outer_tested {a η : ℝ} (hη : 0 < η) {c e : Layer} (h₁ : a ≤ time c) (h₂ : time e ≤ a+T)
    (h₃ : time c < time e) : ∃ c' e', Tested 0 T c' ∧ Tested 0 T e' ∧ slide a c' ≤ c ∧
      e ≤ slide a e' ∧ time c-time (slide a c') < η ∧ time (slide a e')-time e < η := by
  obtain ⟨c',e',tc,te,lc,le,sc,se⟩ := outer_layers (a := 0) (T := T) hη (c := slide (-a) c)
    (d := slide (-a) e) (by rw [time_slide]; linarith) (by rw [time_slide]; linarith)
    (by rw [time_slide,time_slide]; linarith)
  refine ⟨c',e',tc,te,?_,?_,?_,?_⟩
  · have := slide_le (r := a).mpr lc
    rwa [slide_undo] at this
  · have := slide_le (r := a).mpr le
    rwa [slide_undo] at this
  · simp only [time_slide] at sc ⊢; linarith
  · simp only [time_slide] at se ⊢; linarith

/-- Tested layers just inside a pair of layers of the slab [a, a + T]. -/
lemma inner_tested {a η : ℝ} (hη : 0 < η) {c e : Layer} (h₁ : a ≤ time c) (h₂ : time e ≤ a+T)
    (h₃ : time c < time e) : ∃ c' e', Tested 0 T c' ∧ Tested 0 T e' ∧ c ≤ slide a c' ∧
      slide a e' ≤ e ∧ time c' < time e' ∧ time (slide a c')-time c < η ∧
      time e-time (slide a e') < η := by
  obtain ⟨c',e',tc,te,lc,le,hl,sc,se⟩ := inner_layers (a := 0) (T := T) hη (c := slide (-a) c)
    (d := slide (-a) e) (by rw [time_slide]; linarith) (by rw [time_slide]; linarith)
    (by rw [time_slide,time_slide]; linarith)
  refine ⟨c',e',tc,te,?_,?_,hl,?_,?_⟩
  · have := slide_le (r := a).mpr lc
    rwa [slide_undo] at this
  · have := slide_le (r := a).mpr le
    rwa [slide_undo] at this
  · simp only [time_slide] at sc ⊢; linarith
  · simp only [time_slide] at se ⊢; linarith

/-- **The tests give the comparison at all layers**, with C + 1 in place of C. -/
theorem fits_compare (hU : U.Steady) (hT : 0 ≤ T) (hu : 1 ≤ u) {a : ℝ} {X : AxisZ}
    (hX : RegularAxis X) (hf : U.Fits ε C k T y u a X) : U.Comparison ε (C+1) k a T y u X := by
  intro c e hc he h₁ h₂ h₃ i j
  have hα := U.α_pos
  have hd := U.d_pos
  set h := time e-time c with hhd
  have hh : 0 < h := sub_pos.mpr h₃
  let x := (j:ℝ)-i
  let V : ℝ → ℝ := fun h => U.allowance T y u (U.α*h) i j
  have hV (h) : 1 ≤ V h := allowance_one hT hu _ i j
  have hVk (h) : 0 < V h^k := pow_pos (zero_lt_one.trans_le (hV h)) k
  let Ψ : ℝ → ℝ := fun h => U.Φ (U.α*h) x/U.d
  let E : ℝ → ℝ := fun h => U.A (U.α*h)/U.d*V h^k
  let w := U.v
  let σ := E h
  have hσ : 0 < σ :=
    mul_pos (div_pos (zero_lt_one.trans_le (U.one_le _)) hd) (hVk h)
  have cα : ContinuousAt (fun h : ℝ => U.α*h) h := continuousAt_const.mul continuousAt_id
  have cV : ContinuousAt V h := allowance_steady hT h i j
  have cE : ContinuousAt E h :=
    ((hU.scale.continuousAt.comp cα).div_const _).mul (cV.pow k)
  have cΨ : ContinuousAt Ψ h :=
    (ContinuousAt.comp (f := fun h : ℝ => U.α*h) (g := fun h => U.Φ h x)
      (hU.shape x _ (mul_pos hα hh)) cα).div_const _
  have c₁ : ContinuousAt (fun h => (1-ε)*Ψ h-C*E h) h :=
    (continuousAt_const.mul cΨ).sub (continuousAt_const.mul cE)
  have c₂ : ContinuousAt (fun h => (1+ε)*Ψ h+C*E h) h :=
    (continuousAt_const.mul cΨ).add (continuousAt_const.mul cE)
  have hstay : ∀ η : ℝ, 0 < η → η ≤ σ/(4*(|w|+1)) → |w| * (η+η) ≤ σ/2 := by
    intro η hp hη
    rw [le_div_iff₀ (by positivity)] at hη
    linarith only [hη,hp]
  have eΨ : U.d*Ψ h = U.Φ (U.α*h) x := mul_div_cancel₀ _ hd.ne'
  have eE : U.d*E h = U.A (U.α*h)*V h^k := by
    change U.d*(U.A (U.α*h)/U.d*V h^k) = _
    rw [← mul_assoc,mul_div_cancel₀ _ hd.ne']
  constructor
  · -- the lower bound, from tested layers outside
    rintro p ⟨hp,hps,hpf⟩
    have g : ∀ᶠ h' in 𝓝 h, (1-ε)*Ψ h-C*E h-σ/2 < (1-ε)*Ψ h'-C*E h' :=
      c₁.eventually_const_lt (by dsimp only; linarith only [hσ])
    obtain ⟨η,hη,hg⟩ := Metric.eventually_nhds_iff.mp g
    let ζ := min (η/2) (σ/(4*(|w|+1)))
    have hζ : 0 < ζ := by positivity
    obtain ⟨c',e',tc,te,lc,le,sc,se⟩ := outer_tested hζ h₁ h₂ h₃
    have oc := Shells.HistoryJoin.time_mono lc
    have oe := Shells.HistoryJoin.time_mono le
    obtain ⟨o,ho,ho₁,ho₂,ho₃⟩ := prolong hX hc he (slide_layer tc.layer) (slide_layer te.layer)
      lc le hp w
    have hlt : time c' < time e' := by
      simp only [time_slide] at oc oe
      linarith only [oc,oe,h₃]
    have k₁ := (hf ⟨c',tc⟩ ⟨e',te⟩ i j hlt).1 o ⟨ho,ho₁.trans hps,ho₂.trans hpf⟩
    have k₂ := hg (y := time (slide a e')-time (slide a c')) (by
      rw [Real.dist_eq,abs_lt]
      have : ζ ≤ η/2 := min_le_left _ _
      constructor <;> simp only [hhd] <;> linarith only [sc,se,oc,oe,this,hη])
    have k₃ := hstay ζ hζ (min_le_right _ _)
    have k₄ := mul_le_mul_of_nonneg_left (show (time c-time (slide a c'))+
      (time (slide a e')-time e) ≤ ζ+ζ by linarith only [sc,se]) (abs_nonneg w)
    have k₁' : (1-ε)*Ψ (time (slide a e')-time (slide a c'))-
        C*E (time (slide a e')-time (slide a c')) ≤ o.cost w := by
      refine le_of_eq_of_le ?_ k₁
      change _ = (1-ε)*Ψ (time (slide a e')-time (slide a c'))-
        C*U.A (U.α*(time (slide a e')-time (slide a c')))/U.d*
          V (time (slide a e')-time (slide a c'))^k
      simp only [E]
      ring
    have k₆ : (1-ε)*Ψ h-(C+1)*E h ≤ p.cost w := by
      have : E h = σ := rfl
      linarith only [k₁',k₂,k₃,k₄,ho₃,this]
    have k₇ := mul_le_mul_of_nonneg_left k₆ hd.le
    change (1-ε)*U.Φ (U.α*h) x-(C+1)*U.A (U.α*h)*V h^k ≤ U.d*p.cost w
    refine le_of_eq_of_le ?_ k₇
    linear_combination -(1-ε)*eΨ+(C+1)*eE
  · -- the upper bound, from tested layers inside
    intro hcone hlong
    have hcone' : |x| ≤ U.q*(U.α*h) := hcone
    have hlong' : (C+1)*V h^k ≤ U.α*h := hlong
    have g₁ : ∀ᶠ h' in 𝓝 h, (1+ε)*Ψ h'+C*E h' < (1+ε)*Ψ h+C*E h+σ/2 :=
      c₂.eventually_lt_const (by dsimp only; linarith only [hσ])
    have g₂ : ∀ᶠ h' in 𝓝 h, C*V h'^k < U.α*h' :=
      ContinuousAt.eventually_lt (continuousAt_const.mul (cV.pow k)) cα
        (by change C*V h^k < U.α*h; linarith only [hlong',hVk h])
    have g₃ : ∀ᶠ h' in 𝓝 h, |x| < (1+1)*(U.α*U.q)*h' :=
      (continuousAt_const.mul continuousAt_id).eventually (lt_mem_nhds (by
        change |x| < (1+1)*(U.α*U.q)*h
        have := mul_pos (mul_pos hα U.q_pos) hh
        nlinarith only [this,hcone']))
    obtain ⟨η,hη,hg⟩ := Metric.eventually_nhds_iff.mp (g₁.and (g₂.and g₃))
    let ζ := min (η/2) (σ/(4*(|w|+1)))
    have hζ : 0 < ζ := by positivity
    obtain ⟨c',e',tc,te,lc,le,hlt,sc,se⟩ := inner_tested hζ h₁ h₂ h₃
    have oc := Shells.HistoryJoin.time_mono lc
    have oe := Shells.HistoryJoin.time_mono le
    obtain ⟨m₁,m₂,m₃⟩ := hg (y := time (slide a e')-time (slide a c')) (by
      rw [Real.dist_eq,abs_lt]
      have : ζ ≤ η/2 := min_le_left _ _
      constructor <;> simp only [hhd] <;> linarith only [sc,se,oc,oe,this,hη])
    obtain ⟨p,hp,hp₁,hp₂,hp₃⟩ := (hf ⟨c',tc⟩ ⟨e',te⟩ i j hlt).2 m₃.le
      ((div_le_iff₀' hα).2 m₂.le)
    obtain ⟨o,ho,ho₁,ho₂,ho₃⟩ := prolong hX (slide_layer tc.layer) (slide_layer te.layer) hc he
      lc le hp w
    refine ⟨o,⟨ho,ho₁.trans hp₁,ho₂.trans hp₂⟩,?_⟩
    have k₃ := hstay ζ hζ (min_le_right _ _)
    have k₄ := mul_le_mul_of_nonneg_left (show (time (slide a c')-time c)+
      (time e-time (slide a e')) ≤ ζ+ζ by linarith only [sc,se]) (abs_nonneg w)
    have hp₃' : p.cost w ≤ (1+ε)*Ψ (time (slide a e')-time (slide a c'))+
        C*E (time (slide a e')-time (slide a c')) := by
      refine hp₃.trans_eq ?_
      change (1+ε)*Ψ (time (slide a e')-time (slide a c'))+
        C*U.A (U.α*(time (slide a e')-time (slide a c')))/U.d*
          V (time (slide a e')-time (slide a c'))^k = _
      simp only [E]
      ring
    have k₆ : o.cost w ≤ (1+ε)*Ψ h+(C+1)*E h := by
      have : E h = σ := rfl
      linarith only [hp₃',m₁,k₃,k₄,ho₃,this]
    have k₇ := mul_le_mul_of_nonneg_left k₆ hd.le
    change U.d*o.cost w ≤ (1+ε)*U.Φ (U.α*h) x+(C+1)*U.A (U.α*h)*V h^k
    refine k₇.trans_eq ?_
    linear_combination (1+ε)*eΨ+(C+1)*eE

end TetrominoDeposition.Mix.Strip
