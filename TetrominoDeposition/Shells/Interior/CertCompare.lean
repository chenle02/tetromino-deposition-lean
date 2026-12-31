/-
Le Chen. Compare trajectories at both scripts’ posts, including simultaneous times. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertBox

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

open Diameter (Action Script readDecision read_post LayerRead read_site layer_const)
open Graphical (test_forall test_const test_imp)

def SiteTest (R : ℤ → ℤ → Prop) (a : ℝ) (p q : History) : Prop :=
  R (p.site (before a)) (q.site (before a)) ∧
  (∀ d ∈ p.steps, R (p.site d.post) (q.site d.post)) ∧
  (∀ d ∈ q.steps, R (p.site d.post) (q.site d.post))

private lemma site_of_no_post (p : History) {a c : Layer} (ha : a ≤ c)
    (h : ∀ d ∈ p.steps, d.post ≤ c → d.post ≤ a) :
    p.site a = p.site c := by
  have eq (l : List Decision) (hh : ∀ d ∈ l, d.post ≤ c → d.post ≤ a) :
      l.takeWhile (fun d => decide (d.post ≤ a)) = l.takeWhile (fun d => decide (d.post ≤ c)) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      by_cases he : e.post ≤ c
      · simp [List.takeWhile,he,hh e List.mem_cons_self he,ih (fun d hd => hh d (by simp [hd]))]
      · have he' : ¬ e.post ≤ a := fun h => he (h.trans ha)
        simp [List.takeWhile,he,he']
  rw [History.site,History.site,eq _ h]

lemma SiteTest.at_layer {p q : History} {a : ℝ} {R : ℤ → ℤ → Prop}
    (h : SiteTest R a p q) {c : Layer} (hc : before a ≤ c) : R (p.site c) (q.site c) := by
  let L := p.steps ++ q.steps
  let F := insert (before a) (((L.map Decision.post).toFinset).filter (· ≤ c))
  have hm : before a ∈ F := Finset.mem_insert_self _ _
  let u := F.max' ⟨_,hm⟩
  have hu : u ≤ c ∧ R (p.site u) (q.site u) := by
    rcases Finset.mem_insert.mp (F.max'_mem ⟨_,hm⟩) with he|hr
    · rw [show u = before a from he]
      exact ⟨hc,h.1⟩
    obtain ⟨hd,hc'⟩ := Finset.mem_filter.mp hr
    obtain ⟨d,hd,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    refine ⟨hc',?_⟩
    rw [← show d.post = u from he]
    exact (List.mem_append.mp hd).elim (h.2.1 d) (h.2.2 d)
  have hd (d : Decision) (h : d ∈ L) (hc : d.post ≤ c) : d.post ≤ u :=
    F.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,h,rfl⟩),hc⟩))
  rw [← site_of_no_post p hu.1 (fun d he => hd d (List.mem_append.mpr (.inl he))),
      ← site_of_no_post q hu.1 (fun d he => hd d (List.mem_append.mpr (.inr he)))]
  exact hu.2

variable {a b : ℝ} {p q : History} {X Y : AxisZ}

lemma crossing_on (hp : p.Across X none (before a) (after b)) {c : Layer} :
    p.On none c ↔ IsLayer none c ∧ c ∈ Icc (before a) (after b) := by
  rw [History.On,hp.2.1,hp.2.2]

lemma crossing_post (hp : p.Across X none (before a) (after b)) {d : Decision} (hd : d ∈ p.steps) :
    IsLayer none d.post ∧ d.post ∈ Icc (before a) (after b) := by
  obtain ⟨_,hh,c,hc,hr⟩ := hp.1.2.2.2.2.1 d hd
  rcases hr with ⟨t,e,_,rfl,he,_⟩|⟨_,h,_⟩|⟨_,h,_⟩
  · rw [he] at hh ⊢
    have h : before t ≤ after t := Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl,show (0:Fin 3) ≤ 2 by decide⟩)
    exact ⟨.inr (.inl rfl),hp.2.1.symm.trans_le (hc.trans h),hh.trans_eq hp.2.2⟩
  · cases h
  · cases h

lemma siteTest_iff (hp : p.Across X none (before a) (after b))
    (hq : q.Across Y none (before a) (after b)) (R : ℤ → ℤ → Prop) :
    SiteTest R a p q ↔ ∀ c, p.On none c → q.On none c → R (p.site c) (q.site c) := by
  have H := fun c (h : IsLayer none c ∧ c ∈ Icc (before a) (after b)) =>
    And.intro ((crossing_on hp).mpr h) ((crossing_on hq).mpr h)
  constructor
  · exact fun h _ hc _ => h.at_layer ((crossing_on hp).mp hc).2.1
  · intro h
    have h' := fun c hc => h c (H c hc).1 (H c hc).2
    have he := hp.1.2.2.1
    rw [hp.2.1,hp.2.2] at he
    exact ⟨h' _ ⟨.inl rfl,le_rfl,he⟩,fun _ hd => h' _ (crossing_post hp hd),
      fun _ hd => h' _ (crossing_post hq hd)⟩

lemma siteTest_apart (hp : p.Across X none (before a) (after b))
    (hq : q.Across Y none (before a) (after b)) :
    SiteTest (· ≠ ·) a p q ↔ p.Apart q none := by
  rw [siteTest_iff hp hq]
  exact ⟨fun h c ⟨h₁,h₂,he⟩ => h c h₁ h₂ he,fun h c h₁ h₂ he => h c ⟨h₁,h₂,he⟩⟩

end TetrominoDeposition.Shells.Interior
