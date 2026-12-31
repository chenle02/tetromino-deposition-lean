/-
Le Chen. Site redraw proof, the replay on two fields that differ in a box ending above the
observation. The box may lie above the observation or contain it. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SiteRedrawField
public import TetrominoDeposition.Cell.SiteRedrawMove

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Classical

variable {x x' z : ClockField} {a b r s t : Time} {Λ : Finset ℤ} {y i : ℤ} {h c m m₀ : ℝ} {q : ℕ}

/-- The word of a field, split at the times s, a and r below t. -/
structure Cuts (z : ClockField) (Λ : Finset ℤ) (s a r t : Time)
    (U A R K W Vs Va Vr Vt : List SKey) : Prop where
  top : listed (restart (fun _ => s) z) Λ (t-s) U
  late : listed (restart (fun _ => r) z) Λ (t-r) A
  mid : listed (restart (fun _ => a) z) Λ (r-a) R
  low : listed (restart (fun _ => s) z) Λ (a-s) K
  strip : listed (restart (fun _ => s) z) Λ (r-s) W
  atS : listed z Λ s Vs
  atA : listed z Λ a Va
  atR : listed z Λ r Vr
  atT : listed z Λ t Vt
  eU : sletters U = sletters A ++ (sletters R ++ sletters K)
  eW : sletters W = sletters R ++ sletters K
  eA : sletters Va = sletters K ++ sletters Vs
  eR : sletters Vr = (sletters R ++ sletters K) ++ sletters Vs

lemma cuts_of_splits (h₁ : splits z Λ s t) (h₂ : splits z Λ r t) (h₃ : splits z Λ a r)
    (h₄ : splits z Λ s a) (h₅ : splits z Λ s r) :
    ∃ U A R K W Vs Va Vr Vt, Cuts z Λ s a r t U A R K W Vs Va Vr Vt := by
  obtain ⟨Vt,U,Vs,hVt,hU,hVs,e₁⟩ := h₁
  obtain ⟨Vt₂,A,Vr,hVt₂,hA,hVr,e₂⟩ := h₂
  obtain ⟨Vr₃,R,Va,hVr₃,hR,hVa,e₃⟩ := h₃
  obtain ⟨Va₄,K,Vs₄,hVa₄,hK,hVs₄,e₄⟩ := h₄
  obtain ⟨Vr₅,W,Vs₅,hVr₅,hW,hVs₅,e₅⟩ := h₅
  obtain rfl := hVt₂.unique hVt
  obtain rfl := hVr₃.unique hVr
  obtain rfl := hVr₅.unique hVr
  obtain rfl := hVa₄.unique hVa
  obtain rfl := hVs₄.unique hVs
  obtain rfl := hVs₅.unique hVs
  have eR : sletters Vr₅ = (sletters R ++ sletters K) ++ sletters Vs₅ := by
    rw [e₃, e₄, List.append_assoc]
  refine ⟨U,A,R,K,W,_,_,_,_,hU,hA,hR,hK,hW,hVs,hVa,hVr,hVt,?_,?_,e₄,eR⟩
  · refine List.append_cancel_right (bs := sletters Vs₅) ?_
    rw [← e₁, e₂, eR]
    simp only [List.append_assoc]
  · refine List.append_cancel_right (bs := sletters Vs₅) ?_
    rw [← e₅, eR]

lemma markIn_empty (L : List SKey) : ∀ v ∈ markIn ∅ L, v.2 = false := by
  intro v hv
  obtain ⟨w,-,rfl⟩ := List.mem_map.1 hv
  simp

lemma markIn_sites (S : Set ℤ) (L : List SKey) : ∀ v ∈ markIn S L, v.2 = true → v.1.1 ∈ S := by
  intro v hv hb
  obtain ⟨w,-,rfl⟩ := List.mem_map.1 hv
  exact of_decide_eq_true hb

/-- The replay on two fields. They agree after r, up to a, and between a and r away
from S. If no site of S starts a chain of K₀ launches between s and r, if the old height
at r is at most m on S, the new height at a at least m₀ on S, and if the height at s
drops and the height at the output rises by at most c, then a counted site i of the old
field is counted in the new one with 2c more allowance, or it is within K₀ of a site j
of S and so is a site k counted in the new field. -/
theorem replay_above (S : Set ℤ) {K₀ : ℕ}
    {U A R K W Vs Va Vr Vt U' A' R' K' W' Vs' Va' Vr' Vt' : List SKey}
    (g : Cuts x (wideBox q) s a r t U A R K W Vs Va Vr Vt)
    (g' : Cuts x' (wideBox q) s a r t U' A' R' K' W' Vs' Va' Vr' Vt')
    (hT : restart (fun _ => r) x' = restart (fun _ => r) x)
    (hB : ∀ p : Tag, ∀ τ ≤ a-s, restart (fun _ => s) x' p τ = restart (fun _ => s) x p τ)
    (hO : ∀ p : Tag, p.1 ∉ S → ∀ τ, restart (fun _ => a) x' p τ = restart (fun _ => a) x p τ)
    (d : ∀ j ∈ S, ¬ deep K₀ j (sletters W)) (d' : ∀ j ∈ S, ¬ deep K₀ j (sletters W'))
    (hm : ∀ j ∈ S, (sletters Vr).foldr readRow flat j ≤ m)
    (h0 : ∀ j ∈ S, m₀ ≤ (sletters Va').foldr readRow flat j) (hc : m - m₀ ≤ c)
    (hs : ∀ i, (sletters Vs).foldr readRow flat i ≤ (sletters Vs').foldr readRow flat i + c)
    (ht : (sletters Vt').foldr readRow flat y ≤ (sletters Vt).foldr readRow flat y + c)
    (hx : siteWord x s t y h q i) :
    siteWord x' s t y (h + 2*c) q i ∨ ∃ j ∈ S, |i - j| < (K₀:ℤ) ∧
      ∃ k, |k - j| < (K₀:ℤ) ∧ siteWord x' s t y (h + 2*c) q k := by
  obtain ⟨U₀,Vs₀,Vt₀,hU₀,hVs₀,hVt₀,p,w,hp⟩ := hx
  rw [hU₀.unique g.top, g.eU] at w
  rw [hVs₀.unique g.atS, hVt₀.unique g.atT] at hp
  have eA : A' = A := by
    have := g'.late
    rw [hT] at this
    exact this.unique g.late
  have eK : K' = K := (listed_congr (fun p _ τ hτ => hB p τ hτ) g'.low).unique g.low
  have eR : (R'.filter fun w => decide (w.1.1 ∉ S)) = R.filter fun w => decide (w.1.1 ∉ S) :=
    (listed_congr (fun p hp τ _ => hO p (Finset.mem_filter.1 hp).2 τ)
      (listed_filter (fun j => j ∉ S) g'.mid)).unique (listed_filter (fun j => j ∉ S) g.mid)
  have key := site_replay_near (x := y) (i := i) (q := p) (m := m) (m₀ := m₀) (K := K₀) S
    (A := markIn ∅ A) (R := markIn S R) (R' := markIn S R') (L := markIn ∅ K)
    (markIn_empty A) (markIn_empty K) (markIn_sites S R)
    (by rw [kept_markIn, kept_markIn, eR])
    ((sletters Vs).foldr readRow flat) ((sletters Vs').foldr readRow flat)
    (by rw [allOf_append, all_markIn, all_markIn, ← g.eW]; exact d)
    (by rw [allOf_append, all_markIn, all_markIn, ← eK, ← g'.eW]; exact d')
    (by
      rw [allOf_append, all_markIn, all_markIn]
      intro j hj
      rw [← List.foldr_append, ← g.eR]
      exact hm j hj)
    (by
      rw [all_markIn]
      intro j hj
      rw [← List.foldr_append, ← eK, ← g'.eA]
      exact h0 j hj)
    (by simpa only [allOf_append, all_markIn] using w)
  have eU' : allOf (markIn ∅ A ++ (markIn S R' ++ markIn ∅ K)) = sletters U' := by
    rw [g'.eU, eA, eK]
    simp only [allOf_append, all_markIn]
  rw [eU'] at key
  rcases key with ⟨p',hpp,w'⟩ | ⟨j,hj,hij,k,p',w',hkj,hk⟩
  · refine .inl ⟨U',Vs',Vt',g'.top,g'.atS,g'.atT,p',w',?_⟩
    have : (p:ℝ) ≤ p' := by exact_mod_cast hpp
    linarith [hs i]
  · refine .inr ⟨j,hj,hij,k,hkj,U',Vs',Vt',g'.top,g'.atS,g'.atT,p',w',?_⟩
    linarith

/-- The height at the observation drops by at most m - m₀ when the launches of a box
below it change: the old height at s is at most m on S and the common height at the
bottom b of the box is at least m₀ on S. -/
theorem rest_drop (S : Set ℤ) (h₁ : splits x Λ b s) (h₂ : splits x' Λ b s)
    (hB : ∀ p : Tag, ∀ τ ≤ b, x' p τ = x p τ)
    (hO : ∀ p : Tag, p.1 ∉ S → ∀ τ, restart (fun _ => b) x' p τ = restart (fun _ => b) x p τ)
    {V V' Vb : List SKey} (hV : listed x Λ s V) (hV' : listed x' Λ s V') (hVb : listed x Λ b Vb)
    (h0 : ∀ j ∈ S, m₀ ≤ (sletters Vb).foldr readRow flat j)
    (hm : ∀ j ∈ S, (sletters V).foldr readRow flat j ≤ m) (i : ℤ) :
    (sletters V).foldr readRow flat i ≤
      (sletters V').foldr readRow flat i + max (m - m₀) 0 := by
  obtain ⟨V₁,R,K,hV₁,hR,hK,e⟩ := h₁
  obtain ⟨V₂,R',K',hV₂,hR',hK',e'⟩ := h₂
  obtain rfl := hV₁.unique hV
  obtain rfl := hV₂.unique hV'
  obtain rfl := hK.unique hVb
  have eK : K' = K := (listed_congr (fun p _ τ hτ => hB p τ hτ) hK').unique hK
  have eR : (R'.filter fun w => decide (w.1.1 ∉ S)) = R.filter fun w => decide (w.1.1 ∉ S) :=
    (listed_congr (fun p hp τ _ => hO p (Finset.mem_filter.1 hp).2 τ)
      (listed_filter (fun j => j ∉ S) hR')).unique (listed_filter (fun j => j ∉ S) hR)
  rw [e, List.foldr_append] at hm ⊢
  rw [e', eK, List.foldr_append]
  have d := (fold_deleted (G := (sletters K).foldr readRow flat) S (markIn S R)
    (markIn_sites S R) (by rw [all_markIn]; exact hm) h0 i).2
  have d' := kept_le (markIn S R') ((sletters K).foldr readRow flat) i
  rw [all_markIn, kept_markIn] at d d'
  rw [eR] at d'
  linarith

end Competition

end TetrominoDeposition.Cell
