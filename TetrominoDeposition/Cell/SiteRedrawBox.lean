/-
Le Chen. Site redraw proof, the redraw of one box: which sites are counted after the launches
in S × (b,r] are drawn again. If the box ends at or below the observation the counted sites
stay. If it ends above, a counted site stays or is replaced by one near the box. Book, Chapter
15.
-/
module

public import TetrominoDeposition.Cell.SiteRedrawAbove

@[expose] public section
noncomputable section

open Function Set Filter MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open SpatialTest BoxRedraw

open scoped Classical

variable {n : Counts} {B : Bits} {b r s t : Time} {y : ℤ} {h : ℝ}

/-- The words that the comparison reads in the box of size q. -/
def readable (z : ClockField) (b r s t : Time) (q : ℕ) : Prop :=
  (splits z (wideBox q) r t ∧ splits z (wideBox q) b r) ∧
    (r ≤ s → splits z (wideBox q) r s) ∧ (s ≤ r → splits z (wideBox q) s r) ∧
    (b ≤ s → splits z (wideBox q) b s) ∧ splits z (wideBox q) s t ∧
    (s ≤ r → splits z (wideBox q) (max b s) r) ∧ splits z (wideBox q) s (max b s) ∧
    splits z (wideBox q) b (max b s)

lemma readable_set (b r s t : Time) (q : ℕ) :
    MeasurableSet {z : ClockField | readable z b r s t q} := by
  have imp : ∀ (p : Prop) (u v : Time),
      MeasurableSet {z : ClockField | p → splits z (wideBox q) u v} := by
    intro p u v
    by_cases hp : p
    · simpa only [hp, true_imp_iff] using splits_set (wideBox q) u v
    · simp only [hp, false_imp_iff]; exact MeasurableSet.univ
  exact ((splits_set _ r t).inter (splits_set _ b r)).inter ((imp _ r s).inter
    ((imp _ s r).inter ((imp _ b s).inter ((splits_set _ s t).inter ((imp _ _ r).inter
      ((splits_set _ s _).inter (splits_set _ b _)))))))

lemma field_readable (hn : regular n) (B : Bits) (hbr : b ≤ r) (hrt : r ≤ t) (hst : s ≤ t)
    (q : ℕ) : readable (fieldOf n B) b r s t q :=
  ⟨⟨field_splits hn B hrt _,field_splits hn B hbr _⟩,fun h => field_splits hn B h _,
    fun h => field_splits hn B h _,fun h => field_splits hn B h _,field_splits hn B hst _,
    fun h => field_splits hn B (max_le hbr h) _,field_splits hn B (le_max_right _ _) _,
    field_splits hn B (le_max_left _ _) _⟩

/-- What is asked of the box: both fields pass the depth test with k+1 launches, and the
heights at the bottom lie between m₀ on S and m₁ within 4k sites of S. -/
structure Calm (n : Counts) (B : Bits) (x' : ClockField) (S Λ₀ Λ₁ : Finset ℤ) (k : ℕ)
    (A : Tag → Set Time) (b r : Time) (m₀ m₁ : ℝ) : Prop where
  reads : ∀ p : Tag, p.1 ∈ Λ₀ → Ioc b r ⊆ A p
  wide : ∀ i ∈ S, Finset.Icc (i - 4*((k+1 : ℕ):ℤ)) (i + 4*((k+1 : ℕ):ℤ)) ⊆ Λ₀
  near : ∀ i ∈ S, ∀ j : ℤ, |j - i| ≤ 4*(k:ℤ) → j ∈ Λ₁
  old : fieldOf n B ∉ deepSet S (k+1) b r Λ₀ A
  new : x' ∉ deepSet S (k+1) b r Λ₀ A
  lo : ∀ j ∈ S, m₀ ≤ IncrementSupply.rest n (marks B) b j
  up : ∀ j ∈ Λ₁, IncrementSupply.rest n (marks B) b j ≤ m₁

variable {S Λ₀ Λ₁ Λ₂ : Finset ℤ} {k K₀ : ℕ} {A A₂ : Tag → Set Time} {m₀ m₁ : ℝ} {x' : ClockField}

/-- In a large box the old height at the bottom is between the bounds, and both
heights at the top are at most m₁ + k on S. -/
lemma Calm.heights (hn : good n) (hbr : b ≤ r) (g : Calm n B x' S Λ₀ Λ₁ k A b r m₀ m₁) :
    ∀ᶠ q : ℕ in atTop, ∀ V, listed (fieldOf n B) (wideBox q) b V →
      (∀ j ∈ S, m₀ ≤ (sletters V).foldr readRow flat j) ∧
      (∀ M, listed (restart (fun _ => b) (fieldOf n B)) (wideBox q) (r-b) M → ∀ j ∈ S,
        (sletters M).foldr readRow ((sletters V).foldr readRow flat) j ≤ m₁ + k) ∧
      ∀ M, listed (restart (fun _ => b) x') (wideBox q) (r-b) M → ∀ j ∈ S,
        (sletters M).foldr readRow ((sletters V).foldr readRow flat) j ≤ m₁ + k := by
  filter_upwards [box_large Λ₀,
    (Filter.eventually_all_finset Λ₁).2 fun j _ => field_rest hn B b j,
    (Filter.eventually_all_finset S).2 fun j _ => field_rest hn B b j] with q hq h₁ h₂ V hV
  have first : ∀ i ∈ S, ∀ j : ℤ, |j - i| ≤ 4*(k:ℤ) →
      (sletters V).foldr readRow flat j ≤ m₁ := by
    intro i hi j hj
    obtain ⟨V',hV',e⟩ := h₁ j (g.near i hi j hj)
    rw [hV.unique hV', e]
    exact g.up j (g.near i hi j hj)
  refine ⟨fun j hj => ?_,fun M hM => height_of_test hbr g.reads hq g.wide g.old hM first,
    fun M hM => height_of_test hbr g.reads hq g.wide g.new hM first⟩
  obtain ⟨V',hV',e⟩ := h₂ j hj
  rw [hV.unique hV', e]
  exact g.lo j hj

/-- Two fields that differ in the box have close heights at every later time. -/
lemma Calm.close (hn : good n) (hbr : b ≤ r) (g : Calm n B x' S Λ₀ Λ₁ k A b r m₀ m₁)
    (hB : ∀ p : Tag, ∀ τ ≤ b, x' p τ = fieldOf n B p τ)
    (hT : restart (fun _ => r) x' = restart (fun _ => r) (fieldOf n B))
    (hO : ∀ p : Tag, p.1 ∉ (S : Set ℤ) → ∀ τ,
      restart (fun _ => b) x' p τ = restart (fun _ => b) (fieldOf n B) p τ) :
    ∀ᶠ q : ℕ in atTop, ∀ T : Time, r ≤ T → splits x' (wideBox q) r T →
      splits x' (wideBox q) b r → ∀ V V', listed (fieldOf n B) (wideBox q) T V →
      listed x' (wideBox q) T V' → ∀ i, |(sletters V).foldr readRow flat i -
        (sletters V').foldr readRow flat i| ≤ max (m₁ + k - m₀) 0 := by
  filter_upwards [g.heights hn hbr] with q hq T hrT h₁ h₂ V V' hV hV' i
  obtain ⟨V₁,U₁,M₁,K₁,p⟩ := parts_of_splits (field_splits hn.1 B hrT (wideBox q))
    (field_splits hn.1 B hbr (wideBox q))
  obtain ⟨V₂,U₂,M₂,K₂,p'⟩ := parts_of_splits h₁ h₂
  obtain ⟨a₁,a₂,a₃⟩ := hq K₁ p.2.2.2.1
  rw [hV.unique p.1, hV'.unique p'.1]
  exact compare_fields (S : Set ℤ) hT hB hO p p' (fun j hj => a₁ j (Finset.mem_coe.1 hj))
    (fun j hj => a₂ M₁ p.2.2.1 j (Finset.mem_coe.1 hj))
    (fun j hj => a₃ M₂ p'.2.2.1 j (Finset.mem_coe.1 hj)) i

/-- A box that ends at or below the observation: the counted sites stay. -/
theorem sites_below (hn : good n) (hbr : b ≤ r) (hrs : r ≤ s) (hst : s ≤ t) (z : ClockField)
    (g : Calm n B (redraw (S : Set ℤ) b r (fieldOf n B) z) S Λ₀ Λ₁ k A b r m₀ m₁)
    (hN : ∀ᶠ q : ℕ in atTop, readable (redraw (S : Set ℤ) b r (fieldOf n B) z) b r s t q)
    (hs : settled (redraw (S : Set ℤ) b r (fieldOf n B) z) s t y
      (h + 2 * max (m₁ + k - m₀) 0)) :
    siteSet (fieldOf n B) s t y h ⊆ siteSet (redraw (S : Set ℤ) b r (fieldOf n B) z) s t y
      (h + 2 * max (m₁ + k - m₀) 0) := by
  have px := field_path hn.1 B
  have hB := fun (p : Tag) (τ : Time) (hτ : τ ≤ b) =>
    redraw_before (S₀ := (S : Set ℤ)) hbr (fun p => (px p).1) z p hτ
  have cl := g.close hn hbr hB (redraw_later hbr px z le_rfl)
    (fun p hp τ => redraw_away (fun p => (px p).1) z p hp τ)
  obtain ⟨q,c,N,w,w'⟩ := (cl.and (hN.and ((field_settled hn hst B y h).word.and hs.word))).exists
  intro i hi
  obtain ⟨U,Vs,Vt,hU,hVs,hVt,p,hw,hp⟩ := (w i).2 hi
  obtain ⟨Vt',U',Vs',hVt',hU',hVs',-⟩ := N.2.2.2.2.1
  have eT := hU'
  rw [redraw_later hbr px z hrs] at eT
  have c₁ := abs_le.1 (c s hrs (N.2.1 hrs) N.1.2 Vs Vs' hVs hVs' i)
  have c₂ := abs_le.1 (c t (hrs.trans hst) N.1.1 N.1.2 Vt Vt' hVt hVt' y)
  refine (w' i).1 ⟨U',Vs',Vt',hU',hVs',hVt',p,by rw [eT.unique hU]; exact hw,?_⟩
  linarith [c₁.2, c₂.1]

/-- A box that ends at or above the observation: a counted site stays, or it is within
K₀ of the box and so is a site that is counted after the redraw. -/
theorem sites_above (hn : good n) (hbr : b ≤ r) (hsr : s ≤ r) (hrt : r ≤ t) (z : ClockField)
    (g : Calm n B (redraw (S : Set ℤ) b r (fieldOf n B) z) S Λ₀ Λ₁ k A b r m₀ m₁)
    (hA₂ : ∀ p : Tag, p.1 ∈ Λ₂ → Ioc s r ⊆ A₂ p)
    (hΛ₂ : ∀ i ∈ S, Finset.Icc (i - 4*(K₀:ℤ)) (i + 4*K₀) ⊆ Λ₂)
    (e : fieldOf n B ∉ deepSet S K₀ s r Λ₂ A₂)
    (e' : redraw (S : Set ℤ) b r (fieldOf n B) z ∉ deepSet S K₀ s r Λ₂ A₂)
    (hN : ∀ᶠ q : ℕ in atTop, readable (redraw (S : Set ℤ) b r (fieldOf n B) z) b r s t q)
    (hs : settled (redraw (S : Set ℤ) b r (fieldOf n B) z) s t y
      (h + 2 * max (m₁ + k - m₀) 0)) :
    ∀ i ∈ siteSet (fieldOf n B) s t y h,
      i ∈ siteSet (redraw (S : Set ℤ) b r (fieldOf n B) z) s t y (h + 2 * max (m₁ + k - m₀) 0) ∨
      ∃ j ∈ S, |i - j| < (K₀:ℤ) ∧ ∃ l ∈ siteSet (redraw (S : Set ℤ) b r (fieldOf n B) z) s t y
        (h + 2 * max (m₁ + k - m₀) 0), |l - j| < (K₀:ℤ) := by
  have hst := hsr.trans hrt
  have px := field_path hn.1 B
  have hB := fun (p : Tag) (τ : Time) (hτ : τ ≤ b) =>
    redraw_before (S₀ := (S : Set ℤ)) hbr (fun p => (px p).1) z p hτ
  have hT := redraw_later (S₀ := (S : Set ℤ)) hbr px z le_rfl
  have hO := fun (p : Tag) (hp : p.1 ∉ (S : Set ℤ)) (τ : Time) =>
    redraw_away (a := b) (r := r) (fun p => (px p).1) z p hp τ
  obtain ⟨q,c,H,N,w,w',large⟩ := ((g.close hn hbr hB hT hO).and ((g.heights hn hbr).and
    (hN.and ((field_settled hn hst B y h).word.and (hs.word.and (box_large Λ₂)))))).exists
  obtain ⟨⟨N₁,N₂⟩,-,N₃,N₄,N₅,N₆,N₇,N₈⟩ := N
  obtain ⟨U,A₁,R,K,W,Vs,Va,Vr,Vt,G⟩ := cuts_of_splits (field_splits hn.1 B hst (wideBox q))
    (field_splits hn.1 B hrt _) (field_splits hn.1 B (max_le hbr hsr) _)
    (field_splits hn.1 B (le_max_right b s) _) (field_splits hn.1 B hsr _)
  obtain ⟨U',A₁',R',K',W',Vs',Va',Vr',Vt',G'⟩ := cuts_of_splits N₅ N₁ (N₆ hsr) N₇ (N₃ hsr)
  -- the heights at the top and at the bottom of the box
  obtain ⟨Vr₀,M,Kb,hVr₀,hM,hKb,eVr⟩ := field_splits hn.1 B hbr (wideBox q)
  obtain ⟨lo,hi₁,-⟩ := H Kb hKb
  have top : ∀ j ∈ (S : Set ℤ), (sletters Vr).foldr readRow flat j ≤ m₁ + k := by
    intro j hj
    rw [G.atR.unique hVr₀, eVr, List.foldr_append]
    exact hi₁ M hM j (Finset.mem_coe.1 hj)
  have bot : ∀ j ∈ (S : Set ℤ), m₀ ≤ (sletters Va').foldr readRow flat j := by
    intro j hj
    obtain ⟨V₁,M₁,K₁,hV₁,-,hK₁,e₁⟩ := N₈
    have eK : K₁ = Kb := (listed_congr (fun p _ τ hτ => hB p τ hτ) hK₁).unique hKb
    rw [G'.atA.unique hV₁, e₁, eK, List.foldr_append]
    exact (lo j (Finset.mem_coe.1 hj)).trans (fold_le _ _ j)
  have drop : ∀ i, (sletters Vs).foldr readRow flat i ≤
      (sletters Vs').foldr readRow flat i + max (m₁ + k - m₀) 0 := by
    intro i
    rcases le_total s b with hsb | hbs
    · rw [(listed_congr (fun p _ τ hτ => hB p τ (hτ.trans hsb)) G'.atS).unique G.atS]
      exact le_add_of_nonneg_right (le_max_right _ _)
    · refine rest_drop (S : Set ℤ) (field_splits hn.1 B hbs (wideBox q)) (N₄ hbs) hB hO
        G.atS G'.atS hKb (fun j hj => lo j (Finset.mem_coe.1 hj)) (fun j hj => ?_) i
      refine le_trans ?_ (top j hj)
      rw [G.eR, List.foldr_append]
      exact fold_le _ _ j
  have out := (abs_le.1 (c t hrt N₁ N₂ Vt Vt' G.atT G'.atT y)).1
  have low : ∀ p : Tag, ∀ τ ≤ max b s - s,
      restart (fun _ => s) (redraw (S : Set ℤ) b r (fieldOf n B) z) p τ =
        restart (fun _ => s) (fieldOf n B) p τ := by
    intro p τ hτ
    rcases le_total s b with hsb | hbs
    · rw [max_eq_left hsb] at hτ
      have : s + τ ≤ b := by rw [← add_tsub_cancel_of_le hsb]; gcongr
      simp only [restart]
      rw [hB p _ this, hB p _ hsb]
    · rw [max_eq_right hbs, tsub_self] at hτ
      have : τ = 0 := le_antisymm hτ zero_le
      subst this
      simp [restart]
  have away : ∀ p : Tag, p.1 ∉ (S : Set ℤ) → ∀ τ,
      restart (fun _ => max b s) (redraw (S : Set ℤ) b r (fieldOf n B) z) p τ =
        restart (fun _ => max b s) (fieldOf n B) p τ := by
    intro p hp τ
    simp only [restart]
    rw [redraw_off (px p).1 hp, redraw_off (px p).1 hp]
  intro i hi
  rcases replay_above (S : Set ℤ) (K₀ := K₀) G G' hT low away
    (fun j hj => shallow_of_test hsr hA₂ large hΛ₂ e G.strip j (Finset.mem_coe.1 hj))
    (fun j hj => shallow_of_test hsr hA₂ large hΛ₂ e' G'.strip j (Finset.mem_coe.1 hj))
    top bot (le_max_left _ _) drop (by linarith) ((w i).2 hi) with u | ⟨j,hj,hij,l,hl,u⟩
  · exact .inl ((w' i).1 u)
  · exact .inr ⟨j,Finset.mem_coe.1 hj,hij,l,(w' l).1 u,hl⟩

end Competition

end TetrominoDeposition.Cell
