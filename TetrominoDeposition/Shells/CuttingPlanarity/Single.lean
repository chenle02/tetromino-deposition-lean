/-
Le Chen. A post determines its entry in a strictly ordered list. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}
variable {d e : Decision}

lemma unique_post {l : List Decision} (ho : Ordered l) (hd : d ∈ l) (he : e ∈ l)
    (eq : d.post = e.post) : d = e := by
  induction l with
  | nil => cases hd
  | cons f l ih =>
    obtain ⟨hf,hs⟩ := List.pairwise_cons.mp ho
    rcases List.mem_cons.mp hd with rfl | hd <;>
      rcases List.mem_cons.mp he with h | he
    · exact h.symm
    · exact ((hf _ he).ne eq).elim
    · exact ((hf _ hd).ne (h.symm ▸ eq.symm)).elim
    · exact ih hs hd he

lemma ordered_eq {l k : List Decision} (hl : Ordered l) (hk : Ordered k)
    (hm : ∀ d, d ∈ l ↔ d ∈ k) : l = k := by
  let r := fun x y : Decision => x.post < y.post
  have : Std.Antisymm r := ⟨fun _ _ h h' => (lt_asymm h h').elim⟩
  have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  exact List.Pairwise.eq_of_mem_iff (r := r) hl hk hm

lemma site_quiet (ho : Ordered p.steps) (hab : a ≤ b)
    (hempty : ∀ d ∈ p.steps, a < d.post → b < d.post) :
    p.site a = p.site b := by
  have he : (p.restrict a b).steps = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hd
    obtain ⟨hm,ha,hb⟩ := mem_piece.mp hd
    exact (hempty d hm ha).not_ge hb
  rw [site_delta ho,site_delta ho,← past_piece ho ⟨hab,le_refl b⟩,he]
  simp [past]

end TetrominoDeposition.Shells.CuttingPlanarity
