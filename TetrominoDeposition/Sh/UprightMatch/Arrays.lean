/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchArrays.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

/-- If exchanging the last portions of two best paths never loses, two arrays with no
missing entry on V differ there by one real constant. -/
theorem shift_of_exchange {V : Set ℤ} {f g : ℤ → WithBot ℝ} (hf : ∀ i ∈ V, f i ≠ ⊥)
    (hg : ∀ i ∈ V, g i ≠ ⊥) (h : ∀ i ∈ V, ∀ j ∈ V, f i + g j ≤ f j + g i) :
    ∃ a : ℝ, ∀ i ∈ V, g i = f i + (a : WithBot ℝ) := by
  rcases V.eq_empty_or_nonempty with rfl|⟨o,ho⟩
  · exact ⟨0,fun i hi => hi.elim⟩
  obtain ⟨x,hx⟩ := WithBot.ne_bot_iff_exists.mp (hf o ho)
  obtain ⟨y,hy⟩ := WithBot.ne_bot_iff_exists.mp (hg o ho)
  refine ⟨y-x,fun i hi => ?_⟩
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp (hf i hi)
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (hg i hi)
  have h1 := h i hi o ho
  have h2 := h o ho i hi
  rw [← hx,← hy,← hu,← hv] at h1 h2
  rw [← hu,← hv]
  norm_cast at h1 h2 ⊢
  linarith

/-- E:tt-use. If the savings of the unused strips and the net costs of the used ones sum
to at most K, every strip is used and no net cost exceeds H. -/
theorem all_used {F : Finset (Fin 4)} {s b : Fin 4 → ℝ} {H K m : ℝ} (hm : 0 ≤ m)
    (hK : 0 ≤ K) (hH : K+4*m < H) (hs : ∀ i, 10*H ≤ s i) (hb : ∀ i ∈ F, -m ≤ b i+s i)
    (h : ∑ i, (if i ∈ F then b i+s i else s i) ≤ K) :
    F = Finset.univ ∧ ∀ i, b i+s i ≤ H := by
  have low (i : Fin 4) : -m ≤ if i ∈ F then b i+s i else s i := by
    split_ifs with hi
    · exact hb i hi
    · linarith [hs i]
  have one (i : Fin 4) : (if i ∈ F then b i+s i else s i) ≤ K+3*m := by
    have h1 := Finset.add_sum_erase Finset.univ (fun i => if i ∈ F then b i+s i else s i)
      (Finset.mem_univ i)
    have h2 := Finset.card_nsmul_le_sum (Finset.univ.erase i)
      (fun i => if i ∈ F then b i+s i else s i) (-m) fun j _ => low j
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at h2
    norm_num at h2
    linarith
  have used (i : Fin 4) : i ∈ F := by
    by_contra hi
    have := one i
    rw [ite_eq_right hi] at this
    linarith [hs i]
  refine ⟨Finset.eq_univ_iff_forall.mpr used,fun i => ?_⟩
  have := one i
  rw [ite_eq_left (used i)] at this
  linarith

end TetrominoDeposition.Sh.Upright.MatchPort
