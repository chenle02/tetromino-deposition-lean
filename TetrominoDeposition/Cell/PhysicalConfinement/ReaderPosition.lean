/-
Le Chen. Equivalence of avoidance and safe word prefixes. Book, Chapter 16 (E:tt-strip,
E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.ReaderPrefix

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical Chord

namespace Reader

variable {n : Counts} {a : Bits} {x y q : ℤ} {t T : Time}
  {w : Set Time} {l : List ℤ} {z b ζ : ℝ} {top : Bool}

lemma below {r s : Time} : Ioo 0 s ∩ Ioi r = Ioo r s := by
  ext u
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨bot_le.trans_lt h.1,h.2⟩,h.1⟩⟩

lemma avoids_of_kept (h : Route n (marks a) 0 y w l x q)
    (hw : w = queryTimes top 0 t) (hk : kept (excluded T z b ζ) n a y w t l) :
    avoids (excluded T z b ζ) n a top t y l := by
  induction h generalizing top t with
  | @stop y w hn =>
    subst w
    rw [avoids]
    exact ⟨vertical hk (fun u hu hu' => (hn u hu hu').elim),
      fun u hu hu' => hn u hu (cover_iff.mpr hu')⟩
  | @step y w s i g c l x q hs hf hh hl hc ht ih =>
    have he : y = i := sub_eq_zero.mp (Finset.mem_singleton.mp
      (fits_launch (cell_fit a) hf hh hc).1)
    subst i w
    rw [avoids]
    refine ⟨s,hs,hf.1,fun u hu hu' => hl u hu (cover_iff.mpr hu'),?_,
      vertical hk hl, ih (top := false) (t := s) rfl ?_⟩
    · rw [← hf.2] at hc
      exact hc
    refine left_span ht rfl (query_upper hs).1 ?_
    intro r hr p e he j d hj
    rw [below] at hj
    exact hk r (hr.le.trans (query_upper hs).2) (c::p) e (by simp [he]) j
      (weight g (y-y) c + d) (.step ⟨hs,hr⟩ hf hh (fun u hu => hl u hu.1) hc hj)

/-- Construct a safe prefix for each ordinary cut, then use the latest
launch rule to identify the endpoint of any other prefix of this word. -/
lemma avoiding_prefix {F : ℤ → Set Time} (h : avoids F n a top t y l)
    {r : Time} (hr : r ≤ t) :
    ∃ p e i d, l = p ++ e ∧
      Route n (marks a) r y (queryTimes top 0 t ∩ Ioi r) p i d ∧ r ∉ F i := by
  induction l generalizing top y t with
  | nil =>
    rw [avoids] at h
    exact ⟨[],[],y,0,rfl,.stop fun u hu hu' => h.2 u hu.1 (cover_iff.mp hu'),
      h.1 _ ⟨bot_le,hr⟩⟩
  | cons c l ih =>
    rw [avoids] at h
    obtain ⟨s,hs,hf,hl,hc,hspan,ht⟩ := h
    rcases le_or_gt s r with hsr|hsr
    · exact ⟨[],c::l,y,0,rfl,.stop fun u hu hu' =>
        (hl u hu.1 (cover_iff.mp hu')).not_gt (hsr.trans_lt hu.2),
        hspan r ⟨hsr,hr⟩⟩
    obtain ⟨p,e,i,d,he,hi,hout⟩ := ih ht hsr.le
    change Route _ _ _ _ (Ioo 0 s ∩ Ioi r) _ _ _ at hi
    rw [below] at hi
    let g := cell (a (y,Function.leftLim (n y) s))
    have hg : fires n (marks a) y s g := ⟨hf,rfl⟩
    refine ⟨c::p,e,i,_,by simp [he],.step ⟨hs,hsr⟩ hg ?_
      (fun u hu hu' => hl u hu.1 (cover_iff.mp hu')) hc hi,hout⟩
    simp [g,(cell_data _).1]

lemma kept_of_avoids {F : ℤ → Set Time} (h : avoids F n a top t y l) :
    kept F n a y (queryTimes top 0 t) t l := by
  intro r hr p e he i d hi
  obtain ⟨_,_,_,_,he',hi',hout⟩ := avoiding_prefix h hr
  exact (StripPath.agree hi hi' (he.symm.trans he')).1.symm ▸ hout

end Reader

end TetrominoDeposition.Cell.PhysicalConfinement
