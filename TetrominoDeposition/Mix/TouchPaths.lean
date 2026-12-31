/-
Le Chen. Proof that contact on `Ages.Diagram` is contact of the paths of the
sticky layer. Every comparison is the library's times √α; the drift cancels.
-/
module

public import TetrominoDeposition.Mix.TouchTarget
public import TetrominoDeposition.Mix.MedianModel
public import TetrominoDeposition.Mix.Bridge
public import TetrominoDeposition.Mix.NoiseExists

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical Cell IncrementSupply
open Ages (Diagram)

universe v

section Scale

variable {d D : ℝ}

/-- A score in units of √α, less its drift. -/
def scaled (d D : ℝ) (v : WithBot ℝ) : WithBot ℝ := v.map fun x => d * x - D

@[simp] lemma scaled_bot : scaled d D ⊥ = ⊥ := rfl
@[simp] lemma scaled_coe (x : ℝ) : scaled d D x = ((d * x - D : ℝ) : WithBot ℝ) := rfl

lemma scaled_eq_bot {v : WithBot ℝ} : scaled d D v = ⊥ ↔ v = ⊥ := by
  induction v using WithBot.recBotCoe with
  | bot => simp
  | coe x => simp

lemma scaled_add (v : WithBot ℝ) (a : ℝ) :
    scaled d D v + ((d * a : ℝ) : WithBot ℝ) = scaled d D (v + (a : WithBot ℝ)) := by
  induction v using WithBot.recBotCoe with
  | bot => simp
  | coe x =>
    rw [← WithBot.coe_add, scaled_coe, scaled_coe, ← WithBot.coe_add]
    congr 1
    ring

lemma scaled_le (hd : 0 < d) {v w : WithBot ℝ} : scaled d D v ≤ scaled d D w ↔ v ≤ w := by
  induction v using WithBot.recBotCoe with
  | bot => simp
  | coe x =>
    induction w using WithBot.recBotCoe with
    | bot => simp
    | coe y =>
      rw [scaled_coe, scaled_coe, WithBot.coe_le_coe, WithBot.coe_le_coe, sub_le_sub_iff_right]
      exact mul_le_mul_iff_right₀ hd

lemma scaled_max (hd : 0 < d) (v w : WithBot ℝ) :
    max (scaled d D v) (scaled d D w) = scaled d D (max v w) :=
  ((show Monotone (scaled d D) from fun _ _ h => (scaled_le hd).mpr h).map_max).symm

end Scale

section Event

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {ω : S}

/-- What the bridge gives at one point of the space. -/
structure Read (ω : S) : Prop where
  finite : ∀ a t : Time, a ≤ t → ∀ x, (noiseRoutes X.d (eClocks X ω) (sNoise X ω) a t x).Finite
  whole : ∀ (p : Time) (y : ℤ), IsGreatest ((fun c => c.2.2) ''
    noiseRoutes X.d (eClocks X ω) (sNoise X ω) 0 p y) (X.score 0 p 0 y ω)
  sites : ∀ (a p : Time) (y x : ℤ) (q : ℝ), X.HasScore a p 0 x y ω q ↔
    IsGreatest (pathRewards X.d (eClocks X ω) (sNoise X ω) a (a + p) y x) q

lemma read_all : ∀ᵐ ω ∂X.law, Read X ω := by
  obtain ⟨hl,hb⟩ := Bridge.stickyBridge S X
  filter_upwards [hb, (search_event hl.clocks), hl.cadlag] with ω hω hg hc
  obtain ⟨U,-,hU⟩ := noiseConstruction X.d
  refine ⟨fun a t hat x => (((hU _ hg.1 _ hc 0).2.2 a t hat x).1),fun p y => ?_,
    fun a p y x q => ?_⟩
  · have h := (hω.2 0 p y 0).1
    simpa only [zero_mul, add_zero, zero_add, NNReal.coe_zero] using h
  · have h := (hω.2 a p y 0).2 x q
    rw [h]
    have e : (fun c : List ℤ × ℤ × ℝ => c.2.2 + 0 * ((x:ℝ) - y)) ''
        {c ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) a (a + p) y | c.2.1 = x} =
        pathRewards X.d (eClocks X ω) (sNoise X ω) a (a + p) y x := by
      ext z
      simp only [zero_mul, add_zero, mem_image, mem_ofPred_eq, pathRewards]
      constructor
      · rintro ⟨⟨c,i,q'⟩,⟨h1,rfl⟩,rfl⟩
        exact ⟨c,h1⟩
      · rintro ⟨c,h1⟩
        exact ⟨(c,x,z),⟨h1,rfl⟩,rfl⟩
    rw [e]

variable {X} {T r : Time}

lemma slab_ends (hr : r ≤ T) :
    (X.slab r (T - r : Time)).val.1 = X.physical r ∧
      (X.slab r (T - r : Time)).val.2 = X.physical T := by
  refine ⟨by simp [Diagram.slab, moveWindow, initialWindow],?_⟩
  change X.physical r + X.physical (T - r : Time) = X.physical T
  apply NNReal.coe_injective
  rw [NNReal.coe_add, physical_cast X r.coe_nonneg, physical_cast X (T - r).coe_nonneg,
    physical_cast X T.coe_nonneg, ← add_div, NNReal.coe_sub hr]
  congr 1
  exact add_sub_cancel _ _

/-- The best path to a site is the passage of the library, scaled. -/
lemma best_passage (h : Read X ω) (hr : r ≤ T) (y i : ℤ) :
    pathBest X.d (eClocks X ω) (sNoise X ω) r T y i =
      scaled X.d (X.drift * (T - r : Time))
        (lift (passage (X.N ω) (marks (X.B ω)) (X.physical r) (X.physical T) i y)) := by
  have hs := h.sites r (T - r) y i
  have hf := h.finite r T hr y
  rw [add_tsub_cancel_of_le hr] at hs
  obtain ⟨e1,e2⟩ := slab_ends (X := X) hr
  simp only [Diagram.HasScore, e1, e2, zero_mul, add_zero] at hs
  cases hp : passage (X.N ω) (marks (X.B ω)) (X.physical r) (X.physical T) i y with
  | bot =>
    rw [pathBest, ite_eq_right]
    · rfl
    · intro hn
      have hfin : (pathRewards X.d (eClocks X ω) (sNoise X ω) r T y i).Finite := by
        refine (hf.image fun c => c.2.2).subset ?_
        rintro q ⟨c,hc⟩
        exact ⟨_,hc,rfl⟩
      obtain ⟨q,hq,hm⟩ := Set.exists_max_image _ id hfin hn
      obtain ⟨k,hk,-⟩ := (hs q).mpr ⟨hq,hm⟩
      rw [hp] at hk
      exact WithBot.bot_ne_coe hk
  | coe k =>
    have hg := (hs _).mp ⟨k,hp,rfl⟩
    rw [pathBest, ite_eq_left ⟨_,hg.1⟩, hg.csSup_eq]
    rfl

lemma rest_score (h : Read X ω) (t : Time) (y : ℤ) :
    pathRest X.d (eClocks X ω) (sNoise X ω) t y =
      X.d * lineScore (X.N ω) (marks (X.B ω)) y (initialWindow (X.physical t)) .output 0 -
        X.drift * t := by
  have e : {q | ∃ i : ℤ, q ∈ pathRewards X.d (eClocks X ω) (sNoise X ω) 0 t y i} =
      (fun c => c.2.2) '' noiseRoutes X.d (eClocks X ω) (sNoise X ω) 0 t y := by
    ext q
    constructor
    · rintro ⟨i,c,hc⟩
      exact ⟨_,hc,rfl⟩
    · rintro ⟨⟨c,i,z⟩,hc,rfl⟩
      exact ⟨i,c,hc⟩
  have hw : X.slab 0 t = initialWindow (X.physical t) := by
    apply Subtype.ext
    simp [Diagram.slab, moveWindow, initialWindow, Diagram.physical]
  rw [pathRest, e, (h.whole t y).csSup_eq, Diagram.score, hw, zero_div]

variable {m : ℕ} {a : ℤ}

lemma right_price (h : Read X ω) (hr : r ≤ T) (i : ℤ) :
    pathBest X.d (eClocks X ω) (sNoise X ω) r T m i + ((X.d * a : ℝ) : WithBot ℝ) =
      scaled X.d (X.drift * (T - r : Time)) (right (X.N ω) (marks (X.B ω)) (X.physical T)
        (X.physical r) m i + ((a:ℝ) : WithBot ℝ)) := by
  rw [best_passage h hr, scaled_add]
  rfl

lemma left_same (h : Read X ω) (hr : r ≤ T) (i : ℤ) :
    pathLeft X.d (eClocks X ω) (sNoise X ω) T r m (X.d * a) i ↔
      isLeft (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r) m a i := by
  have hd := unit_pos X
  have hl : pathBest X.d (eClocks X ω) (sNoise X ω) r T 0 i = scaled X.d
      (X.drift * (T - r : Time)) (left (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r) i) :=
    best_passage h hr 0 i
  have hR : pathBest X.d (eClocks X ω) (sNoise X ω) r T m i = scaled X.d
      (X.drift * (T - r : Time)) (right (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r)
        m i) := best_passage h hr m i
  unfold pathLeft isLeft
  rw [right_price h hr, hl, hR, scaled_eq_bot, scaled_eq_bot]
  refine or_congr ?_ Iff.rfl
  generalize left (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r) i = L
  induction L using WithBot.recBotCoe with
  | bot => simp
  | coe x =>
    constructor
    · rintro ⟨v,hv,hle⟩
      rw [← hv, scaled_le hd] at hle
      exact ⟨x,rfl,hle⟩
    · rintro ⟨v,hv,hle⟩
      rw [← hv] at hle
      exact ⟨_,rfl,(scaled_le hd).mpr hle⟩

lemma cut_same (h : Read X ω) (hr : r ≤ T) :
    cut (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r) m a =
      pathCut X.d (eClocks X ω) (sNoise X ω) T r m (X.d * a) := by
  unfold cut pathCut
  congr 1
  ext i
  exact (left_same h hr i).symm

lemma near_same (h : Read X ω) (hr : r ≤ T) (b : ℝ) (i : ℤ) :
    pathNear X.d (eClocks X ω) (sNoise X ω) T r m (X.d * a) b i ↔
      ((best (X.N ω) (marks (X.B ω)) (X.physical T) m a - b / X.d : ℝ) : WithBot ℝ) ≤
        total (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r) m a i := by
  have hd := unit_pos X
  have hj : pathJoint X.d (eClocks X ω) (sNoise X ω) T r m (X.d * a) i = scaled X.d
      (X.drift * (T - r : Time)) (joint (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r)
        m a i) := by
    rw [pathJoint, right_price h hr, best_passage h hr, scaled_max hd]
    rfl
  unfold pathNear total
  rw [hj, rest_score h, rest_score h, rest_score h]
  unfold best rest
  generalize joint (X.N ω) (marks (X.B ω)) (X.physical T) (X.physical r) m a i = J
  generalize lineScore (X.N ω) (marks (X.B ω)) 0 (initialWindow (X.physical T)) .output 0 = u
  generalize lineScore (X.N ω) (marks (X.B ω)) m (initialWindow (X.physical T)) .output 0 = z
  generalize lineScore (X.N ω) (marks (X.B ω)) i (initialWindow (X.physical r)) .output 0 = c
  have hmax : max (X.d*u - X.drift*T) (X.d*a + (X.d*z - X.drift*T)) =
      X.d * max u (a+z) - X.drift*T := by
    rw [mul_max_of_nonneg _ _ hd.le, mul_add, ← add_sub_assoc, max_sub_sub_right]
  rw [hmax]
  induction J using WithBot.recBotCoe with
  | bot => simp
  | coe x =>
    rw [scaled_coe, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe, WithBot.coe_le_coe,
      NNReal.coe_sub hr]
    have hb : X.d * (b / X.d) = b := mul_div_cancel₀ _ hd.ne'
    constructor
    · intro hh
      refine le_of_mul_le_mul_left ?_ hd
      rw [mul_sub, hb, mul_add]
      linarith
    · intro hh
      have := mul_le_mul_of_nonneg_left hh hd.le
      rw [mul_sub, hb, mul_add] at this
      linarith

end Event

/-- Contact through path scores. -/
theorem touchPaths : TouchPaths.{v} := by
  intro S _ X
  filter_upwards [read_all X] with ω h T r hr m a
  refine ⟨cut_same h hr,fun b => ⟨?_,?_⟩⟩
  · change Contact _ _ _ _ _ _ _ ↔ _
    unfold Contact PathContact
    rw [near_same h hr, near_same h hr, ← cut_same h hr]
  · unfold nearCount near
    congr 2
    ext i
    exact (near_same h hr b i).symm

end TetrominoDeposition.Mix
