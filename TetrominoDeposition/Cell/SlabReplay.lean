/-
Le Chen. A path in a changed field, cut at its first and at its last new launch. The two outer
parts can be replayed in the old field, which may have further launches. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnBridge
public import TetrominoDeposition.Cell.PowerReturnQuiet
public import TetrominoDeposition.Cell.PassageSum
public import TetrominoDeposition.Cell.Stay
public import TetrominoDeposition.Cell.RouteSize

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Cell.Slab

open Graphical Return DisjCert

variable {n n' : Counts} {b : Marks} {B B' : Bits} {s t u v : Time} {x y z : ℤ}

lemma join_scores (hn : good n) (hsu : s ≤ u) (hut : u ≤ t) {p q : ℤ}
    (hp : (p : WithBot ℤ) ≤ passage n b s u x z) (hq : (q : WithBot ℤ) ≤ passage n b u t z y) :
    ((q + p : ℤ) : WithBot ℤ) ≤ passage n b s t x y := by
  rw [add_comm, WithBot.coe_add]
  exact (add_le_add hp hq).trans (join_bound hn hsu hut)

lemma passage_longer (hn : good n) (hsu : s ≤ u) (hut : u ≤ t) {p : ℤ}
    (hp : (p : WithBot ℤ) ≤ passage n b s u x y) : (p : WithBot ℤ) ≤ passage n b s t x y := by
  have := join_scores hn hsu hut hp (q := 0) (by
    rw [WithBot.coe_zero]; exact passage_stay hn hut)
  rwa [zero_add] at this

/-- One launch, on any times around it. -/
lemma step_score (hn : good n) {c : ℤ} {g : Mark} (hf : fires n (marks B) y u g)
    (hit : y - y ∈ footprint g) (hc : c ∈ readers g) (hsu : s < u) (hut : u ≤ t) :
    ((Graphical.weight g (y-y) c : ℤ) : WithBot ℤ) ≤ passage n (marks B) s t (y+c) y := by
  obtain ⟨v,hsv,hvu,hno⟩ := gap_exists (M := B) hn.1 hsu (y+c)
  have h₁ : ((Graphical.weight g (y-y) c + 0 : ℤ) : WithBot ℤ) ≤
      passage n (marks B) v u (y+c) y :=
    best_weight hn hvu.le ⟨[c],.step ⟨hvu,le_rfl⟩ hf hit (fun _ hv _ => hv.2) hc (.stop hno)⟩
  rw [add_zero] at h₁
  have h₂ := join_scores hn hsv hvu.le (p := 0)
    (by rw [WithBot.coe_zero]; exact passage_stay (y := y+c) hn hsv) h₁
  rw [add_zero] at h₂
  exact passage_longer hn hsu.le hut h₂

/-- The tail below a launch is a path up to any later time below the launch. -/
lemma used_shrink {S : Finset Key} {cs : List ℤ} {q : ℤ} (hsu : s < u)
    (h : UsedKeys n b s S y (Ioo s u) cs x q) :
    ∃ v, s ≤ v ∧ v < u ∧ ∀ v', v ≤ v' → v' < u → UsedKeys n b s S y (Ioc s v') cs x q := by
  cases h with
  | stop none =>
    exact ⟨s,le_rfl,hsu,fun v' _ h => .stop fun r hr => none r ⟨hr.1,hr.2.trans_lt h⟩⟩
  | @step _ _ r _ _ _ _ _ _ _ hu fire hit last read hS =>
    exact ⟨r,hu.1.le,hu.2,fun v' h₁ h₂ => .step ⟨hu.1,h₁⟩ fire hit
      (fun r' hr' => last r' ⟨hr'.1,hr'.2.trans_lt h₂⟩) read hS⟩

/-- The launch of a step is at the site of the path. -/
lemma step_site {a c : ℤ} {g : Mark} (hf : fires n (marks B) a u g) (hit : y - a ∈ footprint g)
    (hc : c ∈ readers g) : a = y ∧ |c| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := fits_launch (cell_fit B) hf hit hc
  simp only [Finset.mem_singleton, Finset.mem_insert] at h₁ h₂
  exact ⟨by omega,by rcases h₂ with rfl | rfl | rfl <;> norm_num⟩

variable {Z : Set (ℤ × Time)}

/-- The part up to the last new launch. -/
theorem last_new (hn : good n) (hn' : good n')
    (hZ : ∀ p r g, (p,r) ∉ Z → fires n' (marks B') p r g → fires n (marks B) p r g)
    (cs : List ℤ) : ∀ {S : Finset Key} {y q : ℤ} {t : Time}, s ≤ t →
    UsedKeys n' (marks B') s S y (Ioc s t) cs x q →
    (q : WithBot ℤ) ≤ passage n (marks B) s t x y ∨
    ∃ (σ : Time) (p x₂ Q C : ℤ) (S₂ : Finset Key), s < σ ∧ σ ≤ t ∧ (p,σ) ∈ Z ∧ |x₂ - p| ≤ 1 ∧
      S₂ ⊆ S ∧ Uses n' B' σ (Icc σ t) y x₂ Q S₂ ∧
      (C : WithBot ℤ) ≤ passage n (marks B) s σ x x₂ ∧ q = Q + C := by
  induction cs with
  | nil =>
    intro S y q t hst h
    cases h
    exact .inl (by rw [WithBot.coe_zero]; exact passage_stay hn hst)
  | cons c cs ih =>
    intro S y q t hst h
    cases h with
    | @step _ _ u a g _ _ _ q' S hu fire hit last read hS =>
    obtain ⟨rfl,hc⟩ := step_site fire hit read
    obtain ⟨v₀,h₁,h₂,hS'⟩ := used_shrink hu.1 hS
    obtain ⟨v,h₃,h₄,hno⟩ := gap_exists (M := B') hn'.1 h₂ (a+c)
    have hsv := h₁.trans h₃
    have above : ∀ r ∈ Icc u t ∩ Ioi u, ¬ cover n' (marks B') a r := fun r hr hcov =>
      absurd (last r ⟨hu.1.trans hr.2,hr.1.2⟩ hcov) (not_le.2 hr.2)
    rcases ih hsv (hS' v h₃ h₄) with hq |
      ⟨σ,p,x₂,Q,C,S₂,g₁,g₂,g₃,g₄,g₅,⟨z,r,p',cs₁,cs₂,S₃,S₄,k₁,k₂,rfl,rfl⟩,g₇,rfl⟩
    · by_cases hz : (a,u) ∈ Z
      · refine .inr ⟨u,a,a+c,_,q',insert (a,leftLim (n' a) u) ∅,hu.1,hu.2,hz,by
          rwa [add_sub_cancel_left],Finset.insert_subset_insert _ (Finset.empty_subset _),
          ⟨a,0,_,[],[c],∅,_,.stop above,.step ⟨⟨le_rfl,hu.2⟩,rfl⟩ fire hit
            (fun r hr _ => le_of_eq hr.2)
            read (.stop fun r hr => absurd (hr.1.trans hr.2) (lt_irrefl _)),
            (zero_add _).symm,by rw [Finset.empty_union]⟩,
          passage_longer hn hsv h₄.le hq,by rw [add_zero]⟩
      · exact .inl (join_scores hn hsv (h₄.le.trans hu.2) hq
          (step_score hn (hZ _ _ _ hz fire) hit read h₄ hu.2))
    · have hσu : σ < u := g₂.trans_lt h₄
      refine .inr ⟨σ,p,x₂,_,C,insert (a,leftLim (n' a) u) S₃ ∪ S₄,g₁,(hσu.le).trans hu.2,g₃,g₄,
        ?_,⟨z,_,p',c::cs₁,cs₂,_,S₄,.step ⟨⟨hσu.le,hu.2⟩,hσu⟩ fire hit
          (fun r hr => last r ⟨g₁.trans hr.2,hr.1.2⟩) read (usedKeys_widen k₁ ?_ ?_),?_,rfl,rfl⟩,
        g₇,by ring⟩
      · rw [Finset.insert_union]; exact Finset.insert_subset_insert _ g₅
      · exact fun r hr => ⟨hr.2,hr.1.2.trans_lt h₄⟩
      · intro r hr hnot
        refine hno r ⟨?_,hr.2⟩
        by_contra hle
        exact hnot ⟨⟨hr.1.le,not_lt.1 hle⟩,hr.1⟩
      · have e : Icc σ t ∩ {σ} = Icc σ v ∩ {σ} := by
          ext r
          simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
          constructor
          · rintro ⟨-,rfl⟩; exact ⟨⟨le_rfl,g₂⟩,rfl⟩
          · rintro ⟨-,rfl⟩; exact ⟨⟨le_rfl,hσu.le.trans hu.2⟩,rfl⟩
        rw [e]; exact k₂

/-- The part above the first new launch. -/
theorem first_new (hn : good n) (hn' : good n')
    (hZ : ∀ p r g, (p,r) ∉ Z → fires n' (marks B') p r g → fires n (marks B) p r g)
    (cs : List ℤ) : ∀ {S : Finset Key} {y q : ℤ} {t : Time}, s ≤ t →
    UsedKeys n' (marks B') s S y (Ioc s t) cs x q →
    (q : WithBot ℤ) ≤ passage n (marks B) s t x y ∨
    ∃ (τ : Time) (y₁ A q₁ : ℤ) (S₁ : Finset Key) (cs₁ : List ℤ), s < τ ∧ τ ≤ t ∧ (y₁,τ) ∈ Z ∧
      (A : WithBot ℤ) ≤ passage n (marks B) τ t y₁ y ∧
      (A : WithBot ℤ) ≤ passage n' (marks B') τ t y₁ y ∧
      UsedKeys n' (marks B') s S₁ y₁ (Ioc s τ) cs₁ x q₁ ∧ S₁ ⊆ S ∧ q = A + q₁ := by
  induction cs with
  | nil =>
    intro S y q t hst h
    cases h
    exact .inl (by rw [WithBot.coe_zero]; exact passage_stay hn hst)
  | cons c cs ih =>
    intro S y q t hst h
    cases h with
    | @step _ _ u a g _ _ _ q' S hu fire hit last read hS =>
    obtain ⟨rfl,hc⟩ := step_site fire hit read
    by_cases hz : (a,u) ∈ Z
    · exact .inr ⟨u,a,0,_,_,c::cs,hu.1,hu.2,hz,
        by rw [WithBot.coe_zero]; exact passage_stay hn hu.2,
        by rw [WithBot.coe_zero]; exact passage_stay hn' hu.2,
        .step ⟨hu.1,le_rfl⟩ fire hit (fun _ hr _ => hr.2) read hS,Finset.Subset.refl _,
        (zero_add _).symm⟩
    · obtain ⟨v,h₁,h₂,hS'⟩ := used_shrink hu.1 hS
      have old := step_score hn (hZ _ _ _ hz fire) hit read h₂ hu.2
      have new := step_score hn' fire hit read h₂ hu.2
      rcases ih h₁ (hS' v le_rfl h₂) with hq | ⟨τ,y₁,A,q₁,S₁,cs₁,g₁,g₂,g₃,g₄,g₅,g₆,g₇,rfl⟩
      · exact .inl (join_scores hn h₁ (h₂.le.trans hu.2) hq old)
      · exact .inr ⟨τ,y₁,_,q₁,S₁,cs₁,g₁,g₂.trans (h₂.le.trans hu.2),g₃,
          join_scores hn g₂ (h₂.le.trans hu.2) g₄ old,
          join_scores hn' g₂ (h₂.le.trans hu.2) g₅ new,g₆,
          g₇.trans (Finset.subset_insert _ _),by ring⟩

/-- The three parts of a path with a new launch. -/
theorem three_parts (hn : good n) (hn' : good n')
    (hZ : ∀ p r g, (p,r) ∉ Z → fires n' (marks B') p r g → fires n (marks B) p r g)
    {S : Finset Key} {q : ℤ} {cs : List ℤ} (hst : s ≤ t)
    (h : UsedKeys n' (marks B') s S y (Ioc s t) cs x q) :
    (q : WithBot ℤ) ≤ passage n (marks B) s t x y ∨
    ∃ (τ σ : Time) (y₁ p x₂ A Q C : ℤ) (S₂ : Finset Key), s < σ ∧ σ ≤ τ ∧ τ ≤ t ∧
      (y₁,τ) ∈ Z ∧ (p,σ) ∈ Z ∧ |x₂ - p| ≤ 1 ∧ S₂ ⊆ S ∧
      (A : WithBot ℤ) ≤ passage n (marks B) τ t y₁ y ∧
      Uses n' B' σ (Icc σ τ) y₁ x₂ Q S₂ ∧
      (C : WithBot ℤ) ≤ passage n (marks B) s σ x x₂ ∧ q = A + Q + C := by
  rcases first_new hn hn' hZ cs hst h with g |
    ⟨τ,y₁,A,q₁,S₁,cs₁,g₁,g₂,g₃,g₄,-,g₆,g₇,rfl⟩
  · exact .inl g
  rcases last_new hn hn' hZ cs₁ g₁.le g₆ with k | ⟨σ,p,x₂,Q,C,S₂,k₁,k₂,k₃,k₄,k₅,k₆,k₇,rfl⟩
  · exact .inl (join_scores hn g₁.le g₂ k g₄)
  · exact .inr ⟨τ,σ,y₁,p,x₂,A,Q,C,S₂,k₁,k₂,g₂,g₃,k₃,k₄,k₅.trans g₇,g₄,k₆,k₇,by ring⟩

end TetrominoDeposition.Cell.Slab
