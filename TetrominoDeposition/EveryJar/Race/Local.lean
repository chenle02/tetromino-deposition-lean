/-
Le Chen. T:line-variance (c), the backward search. Book, Chapter 13, finite dependence of the
backward search.
-/
module

public import TetrominoDeposition.Cell.BoxColumns
public import TetrominoDeposition.Graphical.Paths

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter

namespace TetrominoDeposition.EveryJar.Race

open Graphical Cell Cell.Competition

variable {n n' : Counts} {b : Marks} {s t : Time} {x y q : ℤ} {cs : List ℤ}
  {w : Set Time}

/-- The clock comparison used by Graphical.local_flow also copies a particular
route, retaining the full word, both endpoints and the signed reward. -/
private lemma copy_route (hr : Route n b s y w cs x q) (hw : w ⊆ Ioc s t)
    (k : ℕ) (hd : ¬chain n s k y w) (hp : agree n b n' b y k (Ioc s t)) :
    Route n' b s y w cs x q := by
  induction k generalizing y w cs q with
  | zero => exact (hd trivial).elim
  | succ k ih =>
    cases hr with
    | stop no =>
      exact .stop fun v hv hc => no v hv ((cover_agree hp (hw hv)).mpr hc)
    | @step _ _ u a g c rest _ z hu hf hj hm hc ht =>
      have hl : Last n b _ w u a g := ⟨hu, hf, hj, hm⟩
      refine .step hu ((hp a (anchor_near hj k) _ (hw hu) _).mp hf) hj
        (fun v hv hv' => hm v hv ((cover_agree hp (hw hv)).mpr hv')) hc ?_
      exact ih ht (fun _ hv => ⟨hv.1, hv.2.le.trans (hw hu).2⟩)
        (hl.shorter hd hc) (fun i hi => hp i (child_near hj hc hi))

/-- A single anchor interval works for every route queried at y. Removing
columns can only remove chains, so the same depth bound works in reverse. -/
lemma eventual_routes (hn : good n) (hst : s ≤ t) (b : Marks) (y : ℤ) :
    ∀ᶠ Λ : Finset ℤ in atTop, ∀ cs x q,
      Route (columns n Λ) b s y (Ioc s t) cs x q ↔ Route n b s y (Ioc s t) cs x q := by
  obtain ⟨k, hk⟩ := hn.2 s t hst y
  let S := Finset.Icc (y - 4 * ((k : ℤ) + 1)) (y + 4 * ((k : ℤ) + 1))
  filter_upwards [eventually_ge_atTop S] with Λ hΛ cs x q
  have hd : ¬chain (columns n Λ) s (k + 1) y (Ioc s t) := by
    rw [active_columns]
    exact fun hc => hk (subchain_stream hn.1 true hc)
  have hp : agree n b (columns n Λ) b y (k + 1) (Ioc s t) := by
    intro i hi u _ g
    rw [abs_le] at hi
    have hm : i ∈ S := Finset.mem_Icc.mpr (by omega)
    exact fires_columns n (hΛ hm) u b g
  exact ⟨fun h => copy_route h (Subset.refl _) _ hd
    (fun i hi u hu g => (hp i hi u hu g).symm),
    fun h => copy_route h (Subset.refl _) _ hk hp⟩

end TetrominoDeposition.EveryJar.Race
