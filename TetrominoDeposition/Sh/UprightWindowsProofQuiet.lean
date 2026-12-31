/-
Le Chen. T:sh-order, I12e. Splitting or joining through a quiet face. Adapted from
Exchange.WindowsInsert. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofInstant

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (required_plain instant_eq instant_layer)

variable {X : Cell.AxisZ} {T : ℝ} {p q : History} {a c m : Layer} {i y x : ℤ}

lemma split_at (hp : p.Across X none a c) (hm : IsLayer none m) (h1 : a ≤ m) (h2 : m ≤ c) :
    Endpoints X none a m p.start (p.site m) (p.restrict a m) ∧
    Endpoints X none m c (p.site m) p.finish (p.restrict m c) ∧
    pay p = pay (p.restrict a m) + pay (p.restrict m c) := by
  obtain ⟨ha,hc,_⟩ := Exchange.split_at hp hm h1 h2
  refine ⟨ha,hc,?_⟩
  obtain ⟨hv,rfl,rfl⟩ := hp
  exact two_pieces hv ⟨hm,h1,h2⟩

lemma join_at (hp : Endpoints X none a m i y p) (hq : Endpoints X none m c y x q) :
    Endpoints X none a c i x (p.join q) ∧ pay (p.join q) = pay p + pay q ∧
      (p.join q).site m = y := by
  obtain ⟨he,_,hs⟩ := Exchange.join_at hp hq
  exact ⟨he,pay_join _ _,hs⟩

/-- Without a launch at time T, one side of T is as good as the other. -/
lemma instant_far (hX : ∀ i e, ¬ Launch X T (i,e)) {c : Layer} (hc : Shells.after T ≤ c)
    (hp : Endpoints X none (before T) c i x p) :
    ∃ q, Endpoints X none (Shells.after T) c i x q ∧ pay q = pay p := by
  obtain ⟨hv,rfl,rfl⟩ := hp
  obtain ⟨h1,h2,h3⟩ := split_at hv (.inr (.inl rfl)) instant_layer.le hc
  have hs : (p.restrict (before T) (Shells.after T)).steps = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro d hd
    obtain ⟨⟨-,-,-,-,h,-⟩,-,-⟩ := h1.1
    obtain ⟨-,k2,a,ha,hr⟩ := h d hd
    obtain ⟨t,e,h3,rfl,h5,-⟩ := required_plain.mp hr
    rw [h5] at k2
    obtain rfl := instant_eq ha k2
    exact hX _ _ h3
  obtain ⟨e1,e2⟩ := empty_history hs
  have e3 : p.site (Shells.after T) = p.start := by rw [← h1.2.2,e1,h1.2.1]
  exact ⟨_,⟨h2.1,h2.2.1.trans e3,h2.2.2⟩,by rw [h3,e2,zero_add]⟩

lemma instant_near (hX : ∀ i e, ¬ Launch X T (i,e)) {c : Layer}
    (hq : Endpoints X none (Shells.after T) c i x p) :
    ∃ q, Endpoints X none (before T) c i x q ∧ pay q = pay p := by
  have h0 : Endpoints X none (before T) (Shells.after T) i i ⟨before T,Shells.after T,i,[]⟩ := by
    refine ⟨⟨⟨.inl rfl,.inr (.inl rfl),instant_layer.le,.nil,by simp,?_⟩,rfl,rfl⟩,rfl,
      (empty_history rfl).1⟩
    intro a c z h1 h2 hr
    obtain ⟨t,e,h3,rfl,rfl,rfl⟩ := required_plain.mp hr
    obtain rfl := instant_eq h1 h2
    exact absurd h3 (hX _ _)
  obtain ⟨h1,h2,-⟩ := join_at h0 hq
  exact ⟨_,h1,by rw [h2,(empty_history rfl).2,zero_add]⟩

end TetrominoDeposition.Sh.Upright.Windows
