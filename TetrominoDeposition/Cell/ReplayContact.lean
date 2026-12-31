/-
Le Chen. Redraw proof, the replay bound for the counted contact: a field that differs from the
old one only in a box keeps the contact, at a larger allowance. Book, Chapter 15
(E:fixed-replay).
-/
module

public import TetrominoDeposition.Cell.ReplayField

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {B : Bits} {x' : ClockField} {a r s t : Time}

lemma wb_shift {J : WithBot ℝ} {u ρ ρ' c : ℝ} (hρ : |ρ - ρ'| ≤ c)
    (h : ((u:ℝ) : WithBot ℝ) ≤ J + ((ρ:ℝ) : WithBot ℝ)) :
    (((u - c : ℝ)) : WithBot ℝ) ≤ J + ((ρ':ℝ) : WithBot ℝ) := by
  rw [abs_le] at hρ
  induction J using WithBot.recBotCoe with
  | bot => simp at h
  | coe v =>
    rw [← WithBot.coe_add, WithBot.coe_le_coe] at h ⊢
    linarith

/-- Heights that move by at most c keep the contact at the allowance h + 2c. -/
lemma countedBox_shift {Y α i : ℤ} {h c : ℝ} {A R T R' T' : List Letter}
    (hρ : ∀ j, |R.foldr readRow flat j - R'.foldr readRow flat j| ≤ c)
    (hτ : ∀ j, |T.foldr readRow flat j - T'.foldr readRow flat j| ≤ c)
    (hC : countedBox Y α i h A R T) : countedBox Y α i (h + 2*c) A R' T' := by
  unfold countedBox at hC ⊢
  dsimp only at hC ⊢
  have t0 := abs_le.1 (hτ 0)
  have tY := abs_le.1 (hτ Y)
  have hb : max (T'.foldr readRow flat 0) (α + T'.foldr readRow flat Y) ≤
      max (T.foldr readRow flat 0) (α + T.foldr readRow flat Y) + c :=
    max_le (by linarith [le_max_left (T.foldr readRow flat 0) (α + T.foldr readRow flat Y)])
      (by linarith [le_max_right (T.foldr readRow flat 0) (α + T.foldr readRow flat Y)])
  have step : ∀ j : ℤ, ∀ J : WithBot ℝ,
      (((max (T.foldr readRow flat 0) (α + T.foldr readRow flat Y) - h : ℝ)) : WithBot ℝ) ≤
        J + ((R.foldr readRow flat j : ℝ) : WithBot ℝ) →
      (((max (T'.foldr readRow flat 0) (α + T'.foldr readRow flat Y) - (h + 2*c) : ℝ)) :
        WithBot ℝ) ≤ J + ((R'.foldr readRow flat j : ℝ) : WithBot ℝ) := by
    intro j J g
    exact (WithBot.coe_le_coe.2 (by linarith)).trans (wb_shift (hρ j) g)
  exact ⟨⟨step _ _ hC.1.1,step _ _ hC.1.2⟩,step _ _ hC.2⟩

/-- The words that the comparison reads from a field in the box of size q. -/
def nice (z : ClockField) (a r s t : Time) (q : ℕ) : Prop :=
  splits z (Finset.Ico (-q : ℤ) (q+2)) r s ∧ splits z (Finset.Ico (-q : ℤ) (q+2)) r t ∧
    splits z (Finset.Ico (-q : ℤ) (q+2)) a r ∧ ftop z (Finset.Ico (-q : ℤ) (q+1)) s t

lemma nice_set (a r s t : Time) (q : ℕ) : MeasurableSet {z : ClockField | nice z a r s t q} := by
  have e : {z : ClockField | nice z a r s t q} =
      {z | splits z (Finset.Ico (-q : ℤ) (q+2)) r s} ∩
        {z | splits z (Finset.Ico (-q : ℤ) (q+2)) r t} ∩
        {z | splits z (Finset.Ico (-q : ℤ) (q+2)) a r} ∩
        {z | ftop z (Finset.Ico (-q : ℤ) (q+1)) s t} := by
    ext z
    simp only [nice, mem_ofPred_eq, mem_inter_iff, and_assoc]
  rw [e]
  exact (((splits_set _ r s).inter (splits_set _ r t)).inter (splits_set _ a r)).inter
    (ftop_set _ s t)

lemma field_nice (hn : regular n) (B : Bits) (har : a ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (q : ℕ) :
    nice (fieldOf n B) a r s t q :=
  ⟨field_splits hn B hrs _,field_splits hn B (hrs.trans hst) _,field_splits hn B har _,
    field_ftop hn B hst _⟩

open IncrementSupply in
/-- The replay bound. The new field agrees with the old one up to a, has its
increments after r, and its increments after a away from S. If the old heights
at time a are at least m₀ on S and both heights at time r are at most m on S,
a counted contact of the old field at h is one of the new field at
h + 2 (m - m₀). -/
theorem replay_counted (hn : good n) (S : Finset ℤ) (har : a ≤ r) (hrs : r ≤ s) (hst : s ≤ t)
    (Y α i : ℤ) (h : ℝ)
    (hT : restart (fun _ => r) x' = restart (fun _ => r) (fieldOf n B))
    (hTs : restart (fun _ => s) x' = restart (fun _ => s) (fieldOf n B))
    (hB : ∀ p : Tag, ∀ τ ≤ a, x' p τ = fieldOf n B p τ)
    (hO : ∀ p : Tag, p.1 ∉ (S : Set ℤ) → ∀ τ,
      restart (fun _ => a) x' p τ = restart (fun _ => a) (fieldOf n B) p τ)
    (hN : ∀ᶠ q : ℕ in atTop, nice x' a r s t q) {m m₀ : ℝ}
    (h0 : ∀ j ∈ S, m₀ ≤ rest n (marks B) a j) (hm : ∀ j ∈ S, rest n (marks B) r j ≤ m)
    (hm' : ∀ᶠ q : ℕ in atTop, ∀ M K : List SKey,
      listed (restart (fun _ => a) x') (Finset.Ico (-q : ℤ) (q+2)) (r-a) M →
      listed (fieldOf n B) (Finset.Ico (-q : ℤ) (q+2)) a K →
      ∀ j ∈ S, (sletters M).foldr readRow ((sletters K).foldr readRow flat) j ≤ m)
    (hx : fieldOf n B ∈ countedField t s Y α i h) :
    x' ∈ countedField t s Y α i (h + 2 * max (m - m₀) 0) := by
  have ea : ∀ᶠ q : ℕ in atTop, ∀ j ∈ S, ∃ V,
      listed (fieldOf n B) (Finset.Ico (-q : ℤ) (q+2)) a V ∧
        ((sletters V).foldr readRow flat) j = rest n (marks B) a j :=
    (Filter.eventually_all_finset S).2 fun j _ => field_rest hn B a j
  have er : ∀ᶠ q : ℕ in atTop, ∀ j ∈ S, ∃ V,
      listed (fieldOf n B) (Finset.Ico (-q : ℤ) (q+2)) r V ∧
        ((sletters V).foldr readRow flat) j = rest n (marks B) r j :=
    (Filter.eventually_all_finset S).2 fun j _ => field_rest hn B r j
  filter_upwards [hN, hm', ea, er, hx] with q ⟨n₁,n₂,n₃,n₄⟩ hq' ha hr ⟨p,Vs,Vt,hp,hVs,hVt,hC⟩
  -- the old field
  obtain ⟨Vr,M,K,hVr,hM,hK,eVr⟩ := field_splits hn.1 B har (Finset.Ico (-q : ℤ) (q+2))
  obtain ⟨V₁,U₁,K₁,hV₁,hU₁,hK₁,e₁⟩ := field_splits hn.1 B hrs (Finset.Ico (-q : ℤ) (q+2))
  obtain ⟨V₂,U₂,K₂,hV₂,hU₂,hK₂,e₂⟩ :=
    field_splits hn.1 B (hrs.trans hst) (Finset.Ico (-q : ℤ) (q+2))
  have P₁ : parts (fieldOf n B) _ a r s V₁ U₁ M K :=
    ⟨hV₁,hU₁,hM,hK,by rw [e₁, hK₁.unique hVr, eVr]⟩
  have P₂ : parts (fieldOf n B) _ a r t V₂ U₂ M K :=
    ⟨hV₂,hU₂,hM,hK,by rw [e₂, hK₂.unique hVr, eVr]⟩
  -- the new field
  obtain ⟨Vr',M',K',hVr',hM',hK',eVr'⟩ := n₃
  obtain ⟨V₁',U₁',K₁',hV₁',hU₁',hK₁',e₁'⟩ := n₁
  obtain ⟨V₂',U₂',K₂',hV₂',hU₂',hK₂',e₂'⟩ := n₂
  have P₁' : parts x' _ a r s V₁' U₁' M' K' :=
    ⟨hV₁',hU₁',hM',hK',by rw [e₁', hK₁'.unique hVr', eVr']⟩
  have P₂' : parts x' _ a r t V₂' U₂' M' K' :=
    ⟨hV₂',hU₂',hM',hK',by rw [e₂', hK₂'.unique hVr', eVr']⟩
  -- the heights on S
  have G0 : ∀ j ∈ (S : Set ℤ), m₀ ≤ (sletters K).foldr readRow flat j := by
    intro j hj
    obtain ⟨V,hV,e⟩ := ha j (Finset.mem_coe.1 hj)
    rw [hK.unique hV, e]; exact h0 j (Finset.mem_coe.1 hj)
  have Gm : ∀ j ∈ (S : Set ℤ),
      (sletters M).foldr readRow ((sletters K).foldr readRow flat) j ≤ m := by
    intro j hj
    obtain ⟨V,hV,e⟩ := hr j (Finset.mem_coe.1 hj)
    rw [← List.foldr_append, ← eVr, hVr.unique hV, e]; exact hm j (Finset.mem_coe.1 hj)
  have Gm' : ∀ j ∈ (S : Set ℤ),
      (sletters M').foldr readRow ((sletters K).foldr readRow flat) j ≤ m :=
    fun j hj => hq' M' K hM' hK j (Finset.mem_coe.1 hj)
  have c₁ := compare_fields (S : Set ℤ) hT hB hO P₁ P₁' G0 Gm Gm'
  have c₂ := compare_fields (S : Set ℤ) hT hB hO P₂ P₂' G0 Gm Gm'
  rw [hV₁.unique hVs] at c₁
  rw [hV₂.unique hVt] at c₂
  -- the letters after s
  obtain ⟨p',U',hp',hU',e'⟩ := n₄
  have top : sletters p'.1 = sletters p.1 :=
    ftop_same (field_ftop hn.1 B hst _) ⟨p',U',hp',hU',e'⟩ hTs hp hp'
  refine ⟨p',V₁',V₂',hp',hV₁',hV₂',?_⟩
  rw [top]
  exact countedBox_shift c₁ c₂ hC

end Competition

end TetrominoDeposition.Cell
