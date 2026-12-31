/-
Le Chen. ConeModulus, second part: a smaller rectangle has the law of the smaller model.
-/
module

public import TetrominoDeposition.Goe.GeoTail.FirstSide
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Goe.GeoTail

/-! ### A smaller rectangle -/

variable {m n m' n' : ℕ}

/-- The slots of a smaller rectangle. -/
def embed (hm : m' ≤ m) (hn : n' ≤ n) : Slot m' n' → Slot m n :=
  Sum.map (Fin.castLE (by omega)) (Sum.map (Fin.castLE (by omega))
    (Prod.map (Fin.castLE (by omega)) (Fin.castLE (by omega))))

lemma embed_injective (hm : m' ≤ m) (hn : n' ≤ n) : Function.Injective (embed hm hn) :=
  (Fin.castLE_injective _).sumMap ((Fin.castLE_injective _).sumMap
    ((Fin.castLE_injective _).prodMap (Fin.castLE_injective _)))

lemma cast_ofNat {k k' i : ℕ} (hk : k' ≤ k) (hi : i ≤ k') :
    Fin.castLE (by omega : k' + 1 ≤ k + 1) (Fin.ofNat (k' + 1) i) = Fin.ofNat (k + 1) i := by
  ext
  simp [Fin.ofNat, Nat.mod_eq_of_lt (by omega : i < k' + 1),
    Nat.mod_eq_of_lt (by omega : i < k + 1)]

/-- The height reads only its own rectangle. -/
lemma height_embed (hm : m' ≤ m) (hn : n' ≤ n) (x : Slot m n → ℕ) (p q : ℕ) (hp : p ≤ m' + 1)
    (hq : q ≤ n' + 1) : height (x ∘ embed hm hn) p q = height x p q := by
  have b (i : ℕ) (h : i ≤ m') : (x ∘ embed hm hn) (bot i) = x (bot i) := by
    change x (.inl _) = _; rw [cast_ofNat hm h]; rfl
  have l (i : ℕ) (h : i ≤ n') : (x ∘ embed hm hn) (left i) = x (left i) := by
    change x (.inr (.inl _)) = _; rw [cast_ofNat hn h]; rfl
  have c (i j : ℕ) (h : i ≤ m') (h' : j ≤ n') : (x ∘ embed hm hn) (cell i j) = x (cell i j) := by
    change x (.inr (.inr (_, _))) = _; rw [cast_ofNat hm h, cast_ofNat hn h']; rfl
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => rw [height, height]
    | succ q iq => rw [height, height, iq (by omega), l q (by omega)]
  | succ p ip =>
    induction q with
    | zero => rw [height, height, ip 0 (by omega) (by omega), b p (by omega)]
    | succ q iq =>
      rw [height, height, ip _ (by omega) hq, iq (by omega), c p q (by omega) (by omega)]

/-- The law of the smaller rectangle. -/
theorem model_embed (hm : m' ≤ m) (hn : n' ≤ n) {a b s : ℝ} (ha : 0 ≤ a ∧ a < 1)
    (hb : 0 ≤ b ∧ b < 1) (hs : 0 ≤ s ∧ s < 1) :
    (model m n a b s).map (fun x => x ∘ embed hm hn) = model m' n' a b s := by
  have pr (l : Slot m n) : IsProbabilityMeasure (geo (ratio a b s l)) := by
    rcases l with l | l | l
    exacts [geo_prob ha.1 ha.2, geo_prob hb.1 hb.2, geo_prob hs.1 hs.2]
  have pr' (l : Slot m' n') : IsProbabilityMeasure (geo (ratio a b s l)) := by
    rcases l with l | l | l
    exacts [geo_prob ha.1 ha.2, geo_prob hb.1 hb.2, geo_prob hs.1 hs.2]
  have ind : iIndepFun (fun (l : Slot m n) (x : Slot m n → ℕ) => x l)
      (Measure.pi fun l => geo (ratio a b s l)) :=
    iIndepFun_pi (X := fun _ : Slot m n => (id : ℕ → ℕ)) fun _ => aemeasurable_id
  have ind' := ind.precomp (embed_injective hm hn)
  have e := (iIndepFun_iff_map_fun_eq_pi_map
    fun l => (measurable_pi_apply (embed hm hn l)).aemeasurable).1 ind'
  unfold model
  refine e.trans (congrArg Measure.pi (funext fun l => ?_))
  rw [(measurePreserving_eval (fun l => geo (ratio a b s l)) (embed hm hn l)).map_eq]
  rcases l with l | l | l <;> rfl

lemma noLeft_embed (hm : m' ≤ m) (hn : n' ≤ n) (x : Slot m n → ℕ) :
    noLeft (x ∘ embed hm hn) = noLeft x ∘ embed hm hn := by
  funext l; rcases l with l | l | l <;> rfl

lemma noBot_embed (hm : m' ≤ m) (hn : n' ≤ n) (x : Slot m n → ℕ) :
    noBot (x ∘ embed hm hn) = noBot x ∘ embed hm hn := by
  funext l; rcases l with l | l | l <;> rfl

lemma height_mono {x y : Slot m n → ℕ} (h : ∀ l, x l ≤ y l) (p q : ℕ) :
    height x p q ≤ height y p q := by
  induction p generalizing q with
  | zero =>
    induction q with
    | zero => rw [height, height]
    | succ q iq => rw [height, height]; exact Nat.add_le_add iq (h _)
  | succ p ip =>
    induction q with
    | zero => rw [height, height]; exact Nat.add_le_add (ip 0) (h _)
    | succ q iq =>
      rw [height, height]
      exact Nat.add_le_add (max_le_max (ip _) iq) (h _)

end TetrominoDeposition.Goe.GeoTail
