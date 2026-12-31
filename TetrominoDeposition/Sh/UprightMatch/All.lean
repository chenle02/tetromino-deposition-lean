/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchAll.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Four
public import TetrominoDeposition.Sh.UprightMatch.Crude
public import TetrominoDeposition.Shells.Variables.Instant

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables Shells.PassageAgreement Exchange.System

variable {X Y : AxisZ} {o : ZeroOption} {s : System} {J J' : Bool} {p q : History}
  {Q D : Set (ℝ × Tag)} {g c' v : ℝ}

/-- The path moves by at most 2 across one time. -/
lemma jump_near {X : AxisZ} (hc : Cutting X) (hp : p.Valid X o) {t : ℝ}
    (h1 : p.On o (before t)) (h2 : p.On o (after t)) :
    |(p.site (after t):ℝ) - p.site (before t)| ≤ 2 := by
  have h := cut_endpoints hc hp h1 h2 (before_after t).le
  have h3 := (instant h.1.1 (by rw [h.1.2.1,h.1.2.2]; rfl) 0).1
  rwa [h.2.1,h.2.2] at h3

/-- A path that uses no point of D between two layers sees the same launches there, if
the two fields agree off D. -/
lemma sees_off {X Y : AxisZ} (h : ∀ t z, (t,z) ∉ D → (Launch Y t z ↔ Launch X t z)) {a b : Layer}
    (hn : ∀ t, a ≤ before t → after t ≤ b → ¬ Used D p t) : SeesSame Y X p a b :=
  fun t h1 h2 e => h t _ fun hq => hn t h1 h2 ⟨e,hq⟩

/-- E:tt-use for a run p of the changed clocks Y, with the offer g of the class J of the
original system s. Here X is the assignment before the additions Q. Its interior and its
filling need not be those of s. The marks of the book are the points of D, a finite set in
the box off which Y and the axis of s agree: it contains the additions and every launch put
in or taken out by the assignment and the filling. Before the first and after the last use
of D the path is a path of s, where test 2 applies. Between them test 1 of X applies. The
bounds of the one-strip portions are those of `strip_portion`. -/
theorem uses_all (hc : Cutting s.axis) (hY : Cutting Y)
    (hp : p.Across Y o (before (-s.cut.1)) (before s.rest)) (ho : Offered s J p.start g)
    (hQ : Q.Finite) (h : ∀ t z, Launch Y t z ↔ Launch X t z ∨ (t,z) ∈ Q)
    (hD : D.Finite) (hQD : Q ⊆ D) (hk : ∀ t z, (t,z) ∉ D → (Launch Y t z ↔ Launch s.axis t z))
    {I : Fin 4 → Set ℝ} (hI : ∀ i j, i < j → ∀ t ∈ I i, ∀ u ∈ I j, t < u)
    {ρ W B K A gap L δ η τ x c d H : ℝ} {σ : Fin 4 → ℝ} (hρ : 0 < ρ) (hB : 0 < B)
    (hin : ∀ q ∈ Q, ∃ i, q.1 ∈ I i)
    (hbox : ∀ q ∈ D, |q.1| ≤ 2*ρ ∧ |(q.2.1:ℝ)| + 2 ≤ K*W)
    (hT : Swaps.BoundedPaths X o v ρ W B 8 K A L δ η)
    (hT' : Swaps.BoundedPaths s.axis none v ρ W B 8 K A L δ η)
    (hC : Swaps.Connections s.axis o v ρ W B 8 K gap L δ η) (hgap : gap ≤ 1)
    (hbest : ∀ J p c, s.Runs o J p c → c + (pay p) ≤ (Windows.best s J) + τ*B)
    (hq : s.Runs none J' q c') (hx : (Windows.best s J') - x*B ≤ c' + (pay q))
    (q1 : q.On none (before (-(3*ρ)))) (q2 : q.On none (before (3*ρ)))
    (n1 : |(q.site (before (-(3*ρ))):ℝ)| ≤ K*W) (n2 : |(q.site (before (3*ρ)):ℝ)| ≤ K*W)
    (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hx0 : 0 ≤ x) (hcc : 3*L+τ+x ≤ c) (hd : 0 ≤ d)
    (hs : ∀ i, 10*H ≤ σ i)
    (hs' : ∀ i, ∀ t₀ ∈ I i, ∀ t₁ ∈ I i, t₀ ≤ t₁ → p.On o (before t₀) → p.On o (after t₁) →
      Used Q p t₀ → (-d - σ i)*B ≤ (cost v (p.restrict (before t₀) (after t₁))))
    (hV : (cost v p) - g ≤ classCost s v J - (∑ i, σ i - 1)*B) (hH : 1+6*c+4*d < H) :
    ∃ t₀ t₁ : Fin 4 → ℝ, ∀ i, t₀ i ∈ I i ∧ t₁ i ∈ I i ∧ t₀ i ≤ t₁ i ∧
      p.On o (before (t₀ i)) ∧ p.On o (after (t₁ i)) ∧ Used Q p (t₀ i) ∧ Used Q p (t₁ i) ∧
      (∀ t ∈ I i, p.first ≤ before t → after t ≤ p.last → Used Q p t →
        t ∈ Icc (t₀ i) (t₁ i)) ∧
      (cost v (p.restrict (before (t₀ i)) (after (t₁ i)))) ≤ (H - σ i)*B := by
  have hv := hp.1
  have near {t} (hu : Used D p t) : |t| ≤ 2*ρ ∧ |(p.site (before t):ℝ)| + 2 ≤ K*W := by
    obtain ⟨e,hq⟩ := hu
    exact hbox _ hq
  have hσ : 1 + τ < ∑ i, σ i := by
    have h1 : ∑ i : Fin 4, 10*H ≤ ∑ i, σ i := Finset.sum_le_sum fun i _ => hs i
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
    push_cast at h1
    linarith
  have hfs : p.site p.first = p.start := congrArg History.start
    (hY.2.1 p o hv p.first (on_first hv))
  have hoff : Offered s J (p.site p.first) g := by rwa [hfs]
  let M : Set ℝ := {t | p.first ≤ before t ∧ after t ≤ p.last ∧ Used D p t}
  have hF : M.Finite := (hD.image Prod.fst).subset fun t ⟨_,_,e,he⟩ => ⟨_,he,rfl⟩
  have hM : M.Nonempty := by
    by_contra h0
    have h1 : SeesSame Y s.axis p p.first p.last := sees_off hk fun t h1 h2 hu =>
      h0 ⟨t,h1,h2,hu⟩
    have h2 := portion_any hY hv (on_first hv) (on_last hv) hv.2.2.1 h1
    have h4 := cost_split hY hv (on_first hv) v
    have h6 := cut_cost hY hv (on_first hv) (on_first hv) (on_last hv) le_rfl hv.2.2.1 v
    have h7 := run_low (v := v) hbest
      ⟨⟨h2.1.1,h2.1.2.1.trans hp.2.1,h2.1.2.2.trans hp.2.2⟩,h2.2⟩ hoff
    have h8 : (1+τ)*B < (∑ i, σ i)*B := mul_lt_mul_of_pos_right hσ hB
    linarith
  obtain ⟨t₀,m₀,l₀⟩ := hF.exists_minimalFor id M hM
  have lo (t) (ht : t ∈ M) : t₀ ≤ t := (le_total t₀ t).elim id fun h => l₀ ht h
  obtain ⟨t₁,m₁,l₁⟩ := hF.exists_maximalFor id M hM
  have up (t) (ht : t ∈ M) : t ≤ t₁ := (le_total t t₁).elim id fun h => l₁ ht h
  obtain ⟨ob,ob'⟩ := used_on (on_first hv) (on_last hv) m₁.1 m₁.2.1
  have hQu : ∀ {t}, Used Q p t → Used D p t := fun ⟨e,he⟩ => ⟨e,hQD he⟩
  obtain ⟨oa,oa'⟩ := used_on (on_first hv) (on_last hv) m₀.1 m₀.2.1
  have na := near m₀.2.2
  have hK : ∀ {i : ℤ}, |(i:ℝ)| + 2 ≤ K*W → |(i:ℝ)| ≤ K*W := fun h => by linarith
  have t8 : ∀ {t : ℝ}, |t| ≤ 2*ρ → |t| ≤ 8*ρ := fun h => by linarith
  have h3 : |3*ρ| ≤ 8*ρ := by rw [abs_of_pos (by positivity)]; linarith
  have h3' : |-(3*ρ)| ≤ 8*ρ := by rwa [abs_neg]
  have hg : gap*ρ ≤ ρ := by nlinarith
  have pre : SeesSame Y s.axis p p.first (before t₀) := sees_off hk fun t h1 h2 hu =>
    (after_le_before.mp h2).not_ge (lo t ⟨h1,h2.trans ((before_after t₀).le.trans m₀.2.1),hu⟩)
  have hu := portion_any hY hv (on_first hv) oa oa.2.1 pre
  rw [show p.site p.first = p.site (before (-s.cut.1)) by rw [hp.2.1]] at hu hoff
  have h1 := prefix_any (v := v) hc hbest (hp.2.1 ▸ hu) hoff hq q2
    (after_le_before.mpr (by positivity)) hC
    ⟨before_layer o _,before_layer o _,t8 na.1,h3,
      (show gap*ρ ≤ 3*ρ - t₀ by linarith [(abs_le.mp na.1).2]),hK na.2,n2⟩
  rw [← hp.2.1] at h1
  have hmid := (hT' _ (cut_endpoints hc hq.1.1 q1 q2
    (Interior.cyl_before (by linarith))).1.1 h3' h3 (.inl (by
      rw [(cut_endpoints hc hq.1.1 q1 q2 (Interior.cyl_before (by linarith))).2.1]
      exact n1))).1
  have hcB : (3*L+τ+x)*B ≤ c*B := mul_le_mul_of_nonneg_right hcc hB.le
  have hLB := mul_nonneg hL hB.le
  have hxB := mul_nonneg hx0 hB.le
  have key := all_four (m := classCost s v J) (g := g)
    (κ := (cost v (q.restrict (before (3*ρ)) q.last))) hY hv hQ h hI
    (fun q hq => ⟨hin q hq,t8 (hbox q (hQD hq)).1,hK (hbox q (hQD hq)).2⟩) hT (by linarith) hB
    (by linarith) hd oa (t8 na.1) (by linarith) ?_ hs hs' hV hH
  · choose t₀' i0 t₁' i1 k1 k2 k3 k4 k5 k6 k7 k8 using key
    exact ⟨t₀',t₁',fun i => ⟨i0 i,i1 i,k1 i,k3 i,k4 i,k5 i,k6 i,fun t ht h1 h2 hu =>
      k7 i t ht (Interior.cyl_before (lo t ⟨h1,h2,hQu hu⟩)) h2 hu,k8 i⟩⟩
  have na' : ∀ {t}, Used D p t → p.On o (before t) → p.On o (after t) →
      |time (after t)| ≤ 2*ρ ∧ |(p.site (after t):ℝ)| ≤ K*W := fun {t} hu h6 h7 => by
    have h5 := near hu
    have h8 := jump_near hY hv h6 h7
    have h9 := abs_sub_abs_le_abs_sub (p.site (after t):ℝ) (p.site (before t))
    exact ⟨h5.1,by linarith⟩
  -- a suffix that starts after the last mark
  have tail : ∀ e, p.On o e → after t₁ ≤ e → |time e| ≤ 2*ρ → |(p.site e:ℝ)| ≤ K*W →
      (cost v (q.restrict (before (3*ρ)) q.last)) - (2*(L*B)+τ*B+x*B) ≤
        (cost v (p.restrict e p.last)) := fun e oe h1e te se => by
    have hw := portion_any hY hv oe (on_last hv) oe.2.2 (sees_off hk fun t h1 h2 hu =>
      (after_le_before.mp (h1e.trans h1)).not_ge
        (up t ⟨m₁.1.trans ((before_after t₁).le.trans (h1e.trans h1)),h2,hu⟩))
    have h5 := suffix_any (v := v) hc hbest (hp.2.2 ▸ hw) hq hx q1
      (Interior.cyl_before (by linarith)) q2 (Interior.cyl_before (by linarith)) hC
      ⟨before_layer o _,oe.1,h3',t8 te,
        (show gap*ρ ≤ time e - -(3*ρ) by linarith [(abs_le.mp te).1]),n1,se⟩ hmid
    rwa [← hp.2.2] at h5
  intro e oe hme hsame
  have ne : |time e| ≤ 2*ρ ∧ |(p.site e:ℝ)| ≤ K*W := by
    rcases hme with rfl | ⟨t,hu,rfl⟩
    · exact ⟨na.1,hK na.2⟩
    · exact na' (hQu hu) ⟨before_layer o t,by
        rw [hp.2.1]
        exact Interior.cyl_before (Prod.Lex.monotone_fst _ _ (hp.2.1 ▸ oe.2.1)),
        (before_after t).le.trans oe.2.2⟩ oe
  have cmp : after t₁ ≤ e ∨ e ≤ after t₁ := le_total _ _
  rcases cmp with h1e | h1e
  · have h5 := tail e oe h1e ne.1 ne.2
    linarith
  · have hb := na' m₁.2.2 ob ob'
    have h5 := tail _ ob' le_rfl hb.1 hb.2
    have hr := portion_any hY hv oe ob' h1e fun t h1 h2 e' =>
      hsame t h1 (h2.trans ob'.2.2) e'
    have h6 := (hT _ hr.1.1 (hr.1.2.1 ▸ t8 ne.1) (hr.1.2.2 ▸ t8 hb.1) (.inl (by
      rw [hr.2.1]
      exact ne.2))).1
    have h7 := cut_cost hY hv oe ob' (on_last hv) h1e ob'.2.2 v
    linarith

end TetrominoDeposition.Sh.Upright.MatchPort
