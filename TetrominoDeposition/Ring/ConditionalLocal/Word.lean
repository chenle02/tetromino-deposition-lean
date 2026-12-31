/-
Le Chen. The ordinary grid tests characterize returns across every pair of word cuts. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLocal.Inward
public import TetrominoDeposition.Ring.ConditionalLocal.WordExtend

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Returns

open Graphical Confined Box

/-- An interior grid window lies wholly between the two cuts, even if
one of them separates the two copies of a duplicated launch. -/
lemma word_iff {L : ℕ} {w : Time → List (Letter L)} {s t : Time} {x : ℤ}
    {J : Set ℤ} {v E : ℝ} (hp : ∀ a b, a ≤ b → w a <+: w b)
    (hst : s ≤ t) (hx : x ∈ J) (hv : 0 ≤ v) (he : 0 ≤ E) :
    onWord s t x J v E w ↔ tests s t (fun a b =>
      joins {x} J (v * ((b : ℝ) - a) - E) (traceRing ((w b).drop (w a).length))) := by
  constructor
  · intro h k i j hij hj
    have hcut (a : Time) : cut w a (w a).length :=
      ⟨le_rfl,fun r hr => (hp r a hr.le).length_le⟩
    have hs : s ≤ grid s t k i := le_self_add
    have hab := grid_mono s t k hij
    have ret := h _ _ hs hab (grid_end hst hj) _ _ (hp _ _ hs).length_le
      (hp _ _ hab).length_le (hcut _) (hcut _)
    rwa [List.take_length] at ret
  · intro h a b hs hab ht i j _ _ hi hj y hy z hz
    rw [mem_singleton_iff] at hy hz
    subst y
    subst z
    rcases hab.eq_or_lt with hab|hab
    · subst b
      obtain ⟨q,hq,hr⟩ := word_stays (((w a).take j).drop i) x
      refine ⟨q,{x},singleton_subset_iff.mpr hx,?_,hr⟩
      rw [sub_self,mul_zero,zero_sub]
      exact (neg_nonpos.mpr he).trans (by exact_mod_cast hq)
    obtain ⟨k,c,d,hcd,hd,hac,hdb,hprice⟩ := inside hs hab ht hv E
    obtain ⟨q,V,hV,hq,hr⟩ := h k c d hcd hd x (mem_singleton x) x (mem_singleton x)
    obtain ⟨l,r,eq⟩ := inner_slice (hp _ _ (grid_mono s t k hcd)) (hp _ _ hdb.le)
      (hi.1.trans (hp _ _ hac).length_le) (hj.2 _ hdb)
    obtain ⟨p,hp',htp⟩ := pad_return hr l r
    rw [eq]
    exact ⟨p,V,hV,(hprice q hq).trans (Int.cast_le.mpr hp'),htp⟩

end TetrominoDeposition.Ring.Returns
