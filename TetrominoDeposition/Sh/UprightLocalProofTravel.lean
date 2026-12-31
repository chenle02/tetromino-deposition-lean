/-
Le Chen. T:sh-order, I10f. The outward chain and the final stay at the first exterior
site. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalProofActions
public import TetrominoDeposition.Sh.Anchor.Keys
public import TetrominoDeposition.Graphical.Arrivals

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.LocalBox

open Graphical Shells
open Anchor (Span axis pre post)

variable {n : Counts} {a b : Layer} {e u : Time} {i R : ℤ} {K : ℕ}

lemma earlier {c d : Layer} (h : time c < time d) : c < d :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl h)

lemma earlier_ring {t : Time} (h : e < t) (hb : time b = -(e:ℝ)) : post t ≤ b := by
  refine (earlier ?_).le
  rw [hb]
  exact neg_lt_neg (NNReal.coe_lt_coe.mpr h)

/-- The full temporal record may carry earlier rings. Start counting
strictly after e and include the ring at the upper end of the slot. -/
lemma collect (hn : regular n) (hab : Span a b) (hb : time b = -(e:ℝ)) (ha : a ≤ pre u)
    (hK : n i u - n i e = K) :
    ∃ p, path n a b p ∧ p.start = i ∧ (3/4:ℝ)*K ≤ pay p := by
  obtain ⟨p,hp,hs,_,hsite,_⟩ := still hn hab i
  suffices h : K ≤ p.steps.length from ⟨p,hp,hs,
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)) (pay_bounds hn hab hp).1⟩
  rw [← Anchor.used_card hn hab hp,← Finset.card_range K]
  refine Finset.card_le_card_of_injOn (fun j => (i,n i e + j)) ?_ ?_
  · intro j hj
    have hj' : n i e + j < n i u := by
      have := Finset.mem_range.mp hj
      omega
    let t := arrival n i u (n i e + j)
    obtain ⟨hr,he⟩ := arrival_spec hn hj'
    have ht : e < t := before_arrival hn hj' (Nat.le_add_right _ _)
    have htu : t ≤ u := arrival_horizon _ _ _ _
    have h₁ : a ≤ pre t := ha.trans (by
      rcases htu.eq_or_lt with h|h
      · rw [h]
      exact (earlier (c := pre u) (d := pre t) (neg_lt_neg (NNReal.coe_lt_coe.mpr h))).le)
    have h₂ := earlier_ring ht hb
    have req : Required (axis n) none (p.site (pre t)) (pre t) (post t) (some (i,true)) := by
      rw [hsite]
      exact (Anchor.required hn (Anchor.post_zero t)).mpr ⟨t,hr,rfl,rfl,rfl⟩
    obtain ⟨d,hd,hy,hz⟩ := hp.1.2.2.2.2.2 _ _ _ (hp.2.1.trans_le h₁)
      (h₂.trans_eq hp.2.2.symm) req
    exact (Anchor.used_iff hn hab hp _).mpr
      ⟨t,hr,he.symm,d,hd,by rw [hy]; rfl,hz⟩
  · intro j _ k _ he
    exact Nat.add_left_cancel (congrArg Prod.snd he)

def slotIndex (R i : ℤ) : ℕ := (R-i-1).toNat

/-- The path visits the sites from R−d through R in succession.
Launch slots run in decreasing physical time. -/
lemma chain (hn : regular n) (hb : time b = -(e:ℝ))
    {σ : ℕ → Time} (hσ : ∀ j, e < σ j) (hK : n R (σ 0) - n R e = K)
    (d : ℕ) (hab : Span a b) (ha : a ≤ pre (σ d))
    (hr : ∀ i ∈ Ico (R-(d:ℤ)) R, ∃ t : Time, σ (slotIndex R i) < t ∧
      t ≤ σ (slotIndex R i + 1) ∧ ring n i t) :
    ∃ p, path n a b p ∧ p.start = R-(d:ℤ) ∧ (3/4:ℝ)*K ≤ pay p := by
  induction d generalizing a with
  | zero => simpa only [Nat.cast_zero,sub_zero] using collect hn hab hb ha hK
  | succ d ih =>
    let i := R-((d+1:ℕ):ℤ)
    obtain ⟨t,hl,hu,hri⟩ := hr i ⟨le_rfl,by dsimp [i]; omega⟩
    have he : slotIndex R i = d := by unfold slotIndex i; omega
    rw [he] at hl hu
    have hab' : Span (post t) b :=
      ⟨.inr (.inl rfl),hab.2.1,earlier_ring ((hσ d).trans hl) hb,hab.2.2.2⟩
    have ht : post t ≤ pre (σ d) := (earlier (c := post t) (d := pre (σ d)) (neg_lt_neg (NNReal.coe_lt_coe.mpr hl))).le
    have ha' : a ≤ pre t := ha.trans (by
      rcases hu.eq_or_lt with h|h
      · rw [h]
      exact (earlier (c := pre (σ (d+1))) (d := pre t) (neg_lt_neg (NNReal.coe_lt_coe.mpr h))).le)
    obtain ⟨q,hq,hqs,hqp⟩ := ih hab' ht fun j hj =>
      hr _ ⟨le_trans (by omega) hj.1,hj.2⟩
    obtain ⟨f,hf,hfs,hfe,_,hf0⟩ :=
      lead hn hab.1 ha' hri (k := 1) (by decide) (mem_univ _) (mem_univ _)
    have heq : f.finish = q.start := hfe.trans (by rw [hqs]; unfold i; omega)
    refine ⟨_,(Anchor.glue hf hq heq).1,hfs,?_⟩
    rw [pay_join]
    exact hqp.trans (le_add_of_nonneg_left ((by norm_num : (0:ℝ) ≤ 3/4).trans
      ((earns_bounds 1).1.trans hf0)))

end TetrominoDeposition.Sh.Upright.LocalBox
