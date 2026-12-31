/-
Le Chen. A common start and the change of its deficit across outputs. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.VariationValley
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace TetrominoDeposition.Ages

variable {ι : Type*} [LinearOrder ι] {Q : ι → ℕ → ℝ → Prop} {x : ι}
  {f : ι → ℝ} {F S q : ℕ → ℝ} {N : ℕ} {d : ℝ}

/-- The relation records finite values only. A missing pair has no witness. -/
structure OrderedKernel (Q : ι → ℕ → ℝ → Prop) : Prop where
  unique : ∀ {x i a b}, Q x i a → Q x i b → a = b
  exchange : ∀ {x y i j a b}, i < j → y ≤ x → Q x i a → Q y j b →
    ∃ c e, Q y i c ∧ Q x j e ∧ a+b ≤ c+e

/-- The maximum with input f is attained separately at each output. -/
def OutputOn (Q : ι → ℕ → ℝ → Prop) (f : ι → ℝ) (F : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ i ≤ N, (∀ y p, Q y i p → f y+p ≤ F i) ∧ ∃ y p, Q y i p ∧ F i = f y+p

lemma OrderedKernel.between (h : OrderedKernel Q) (hF : OutputOn Q f F N)
    {a b : ℝ} (ha : Q x 0 a) (hb : Q x N b) : ∃ q : ℕ → ℝ, ∀ i ≤ N, Q x i (q i) := by
  have hv (i : ℕ) : ∃ p, i ≤ N → Q x i p := by
    by_cases hi : i ≤ N
    · obtain ⟨y,p,hp,_⟩ := (hF i hi).2
      rcases eq_or_ne i 0 with rfl|h₀
      · exact ⟨a,fun _ => ha⟩
      rcases hi.eq_or_lt with rfl|hN
      · exact ⟨b,fun _ => hb⟩
      rcases le_total y x with hy|hy
      · obtain ⟨_,e,_,he,_⟩ := h.exchange (Nat.pos_of_ne_zero h₀) hy ha hp
        exact ⟨e,fun _ => he⟩
      obtain ⟨c,_,hc,_,_⟩ := h.exchange hN hy hp hb
      exact ⟨c,fun _ => hc⟩
    exact ⟨0,fun hi' => (hi hi').elim⟩
  exact ⟨fun i => (hv i).choose,fun i => (hv i).choose_spec⟩

lemma OrderedKernel.valley (h : OrderedKernel Q) (hF : OutputOn Q f F N)
    (hq : ∀ i ≤ N, Q x i (q i)) :
    (∑ i ∈ Finset.range N, |(F (i+1)-q (i+1))-(F i-q i)|) ≤
      (F 0-q 0)+(F N-q N)-2*f x := by
  have hv (i j k : ℕ) (hi : i < j) (hj : j < k) (hk : k ≤ N) :
      F j-q j ≤ max (F i-q i) (F k-q k) := by
    have hj' := hj.le.trans hk
    have hi' := hi.le.trans hj'
    obtain ⟨y,p,hp,he⟩ := (hF j hj').2
    rcases le_total y x with hy|hy
    · obtain ⟨c,e,hc,he',hb⟩ := h.exchange hi hy (hq i hi') hp
      exact le_max_of_le_left (by linarith only [h.unique he' (hq j hj'),he,hb,(hF i hi').1 y c hc])
    obtain ⟨c,e,hc,he',hb⟩ := h.exchange hj hy hp (hq k hk)
    exact le_max_of_le_right (by linarith only [h.unique hc (hq j hj'),he,hb,(hF k hk).1 y e he'])
  obtain ⟨m,hm,_,he⟩ := valley_min (f := fun i => F i-q i) hv
  change (∑ i ∈ Finset.range N, |(F (i+1)-q (i+1))-(F i-q i)|) =
    (F 0-q 0)+(F N-q N)-2*(F m-q m) at he
  linarith only [he,(hF m hm).1 x (q m) (hq m hm)]

end TetrominoDeposition.Ages
