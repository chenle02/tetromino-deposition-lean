/-
Le Chen. The window test of one system is measurable. The paths are read from their
countable code, and the condition on all layers from the first layer and the steps. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Scripts
public import TetrominoDeposition.Exchange.WindowsDefs

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Cell (AxisZ Tag)
open Graphical (test_exists test_forall test_const test_imp)

private lemma site_keeps {p : History} {a c : Layer} (ha : a ≤ c)
    (h : ∀ d ∈ p.steps, d.post ≤ c → d.post ≤ a) : p.site a = p.site c := by
  have key : ∀ l : List Decision, (∀ d ∈ l, d.post ≤ c → d.post ≤ a) →
      l.takeWhile (fun d => decide (d.post ≤ a)) = l.takeWhile fun d => decide (d.post ≤ c) := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons d l ih =>
      intro h
      by_cases he : d.post ≤ c
      · simp [List.takeWhile, he, h d List.mem_cons_self he,
          ih fun i hi => h i (List.mem_cons_of_mem _ hi)]
      · have h' : ¬ d.post ≤ a := fun h' => he (h'.trans ha)
        simp [List.takeWhile, he, h']
  rw [History.site, History.site, key _ h]

/-- Between two layers, a history visits its site at the first one and those after its steps. -/
lemma stays_iff {o : ZeroOption} {p : History} {e f : Layer} (he : IsLayer o e) (hef : e ≤ f)
    (hp : ∀ d ∈ p.steps, IsLayer o d.post) (K : Set ℤ) :
    (∀ a, IsLayer o a → e ≤ a → a ≤ f → p.site a ∈ K) ↔
      p.site e ∈ K ∧ ∀ d ∈ p.steps, e ≤ d.post → d.post ≤ f → p.site d.post ∈ K := by
  refine ⟨fun h => ⟨h e he le_rfl hef, fun d hd h1 h2 => h _ (hp d hd) h1 h2⟩, ?_⟩
  rintro ⟨h0, h⟩ a - h1 h2
  let F := insert e (((p.steps.map Decision.post).toFinset).filter (· ≤ a))
  have hm : e ∈ F := Finset.mem_insert_self _ _
  have h3 : F.max' ⟨e, hm⟩ ≤ a ∧ p.site (F.max' ⟨e, hm⟩) ∈ K := by
    rcases Finset.mem_insert.1 (F.max'_mem ⟨e, hm⟩) with hr | hr
    · rw [hr]; exact ⟨h1, h0⟩
    · obtain ⟨hl, hc⟩ := Finset.mem_filter.1 hr
      obtain ⟨d, hd, hd'⟩ := List.mem_map.1 (List.mem_toFinset.1 hl)
      have h4 : e ≤ d.post := by rw [hd']; exact F.le_max' _ hm
      refine ⟨hc, ?_⟩
      rw [← hd'] at hc ⊢
      exact h d hd h4 (hc.trans h2)
  rw [← site_keeps h3.1 fun d hd hc => F.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map.2 ⟨d, hd, rfl⟩), hc⟩))]
  exact h3.2

lemma post_layer {o : ZeroOption} {X : AxisZ} {j : Code} (h : j.act o X) :
    IsLayer o (j.post X) := by
  rcases j with j | _ | _
  · exact .inr (.inl rfl)
  · obtain ⟨i, s, rfl⟩ := h
    exact .inr (.inr ⟨by simp, rfl⟩)
  · exact .inr (.inl rfl)

lemma steps_layer {o : ZeroOption} {p : History} {X : AxisZ} (h : Correct o p X) :
    ∀ d ∈ p.steps, IsLayer o d.post := by
  intro d hd
  obtain ⟨_, _, j, _, h1, _, h2, _⟩ := h.2.2.2.2.1 d hd
  rw [h2]
  exact post_layer h1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- What `Runs` asks of the starting site x of a path with the offer c. -/
def Offer (l : Ordered.Offers) (J : Bool) (x : ℤ) (c : ℝ) : Prop :=
  match J with
  | true => ∃ k : Fin l.size, l.site k = x ∧ c = l.offer k
  | false => x = l.j ∧ c = 0

/-- The offers of a class, a finite list of values. -/
def offerAt (l : Ordered.Offers) : Option (Fin l.size) → ℝ
  | some k => l.offer k
  | none => 0

lemma offer_value {l : Ordered.Offers} {J : Bool} {x : ℤ} {c : ℝ} (h : Offer l J x c) :
    ∃ k, c = offerAt l k := by
  cases J
  · exact ⟨none, h.2⟩
  · obtain ⟨k, -, h⟩ := h
    exact ⟨some k, h⟩

/-- The window test of a measurable family of systems with one horizon and one list. -/
theorem catches_test {s : Ω → System} {V : WindowPair} {K : Set ℤ} {l : Ordered.Offers} (L : ℝ)
    (hK : V.region = {q | q.2 ∈ K}) (hV : -V.u ≤ V.w)
    (hX : Measurable fun ω => (s ω).axis) (hr : ∀ ω, RegularAxis (s ω).axis)
    (ho : Measurable fun ω => (s ω).cut) (hh : Measurable fun ω => (s ω).hor)
    (hl : ∀ ω, (s ω).list = l) (hb : ∀ J, Measurable fun ω => (s ω).best J) :
    MeasurableSet {ω | V.Catches (s ω) L} := by
  let a : Ω → Layer := fun ω => before (-(s ω).cut.1)
  let b : Ω → Layer := fun ω => before (s ω).rest
  have ha : Laid a := Laid.before (measurable_fst.comp ho).neg
  have hb' : Laid b := Laid.before (hh.sub (measurable_fst.comp ho))
  let p : ZeroOption → Text → Ω → History := fun o i ω => written o (a ω) (b ω) i (s ω).axis
  let e : Layer := before (-V.u)
  let f : Layer := before V.w
  have hef : e ≤ f := by
    simp only [e, f, before, Prod.Lex.toLex_le_toLex']
    exact ⟨hV, fun _ => le_rfl⟩
  have key : {ω | V.Catches (s ω) L} = {ω | ∀ (o : ZeroOption) (J : Bool) (i : Text)
      (k : Option (Fin l.size)), o ∈ sixOptions → Correct o (p o i ω) (s ω).axis →
      Offer l J (i.1 + (s ω).cut.2) (offerAt l k) →
      (s ω).best J - 5*L ≤ offerAt l k + (p o i ω).reward →
        (p o i ω).site e ∈ V.first ∧ (p o i ω).site f ∈ V.second ∧
        (p o i ω).site e ∈ K ∧ ∀ m ∈ i.2, e ≤ m.1.post (s ω).axis → m.1.post (s ω).axis ≤ f →
          (p o i ω).site (m.1.post (s ω).axis) ∈ K} := by
    ext ω
    have hs (o : ZeroOption) (i : Text) (h : Correct o (p o i ω) (s ω).axis) :
        (∀ c, IsLayer o c → e ≤ c → c ≤ f → (time c, (p o i ω).site c) ∈ V.region) ↔
          (p o i ω).site e ∈ K ∧ ∀ m ∈ i.2, e ≤ m.1.post (s ω).axis →
            m.1.post (s ω).axis ≤ f → (p o i ω).site (m.1.post (s ω).axis) ∈ K := by
      have h1 := stays_iff (K := K) (.inl rfl : IsLayer o e) hef (steps_layer h)
      rw [hK]
      refine h1.trans (and_congr_right fun _ => ?_)
      exact List.forall_mem_map (l := i.2) (f := decide' o (s ω).axis)
        (P := fun d => e ≤ d.post → d.post ≤ f → (p o i ω).site d.post ∈ K)
    have hO (J : Bool) (q : History) (c : ℝ) : (match J with
        | true => ∃ k : Fin (s ω).list.size, (s ω).list.site k = q.start + (s ω).cut.2 ∧
            c = (s ω).list.offer k
        | false => q.start + (s ω).cut.2 = (s ω).list.j ∧ c = 0) ↔
          Offer l J (q.start + (s ω).cut.2) c := by
      rw [← hl ω]; cases J <;> rfl
    constructor
    · intro h o J i k h1 h2 h3 h4
      obtain ⟨h5, h6, h7⟩ := h o h1 J (p o i ω) _
        ⟨(across_iff (hr ω)).2 ⟨i, h2, rfl⟩, (hO J _ _).2 h3⟩ h4
      exact ⟨h5, h6, (hs o i h2).1 h7⟩
    · rintro h o h1 J q c ⟨h2, h3⟩ h4
      obtain ⟨i, h5, rfl⟩ := (across_iff (hr ω)).1 h2
      have h3' := (hO J _ _).1 h3
      obtain ⟨k, rfl⟩ := offer_value h3'
      obtain ⟨h6, h7, h8⟩ := h o J i k h1 h5 h3' h4
      exact ⟨h6, h7, (hs o i h5).2 h8⟩
  rw [key]
  refine test_forall fun o => test_forall fun J => test_forall fun i => test_forall fun k =>
    test_imp (test_const _) (test_imp (correct_test hX ha hb' o i) (test_imp ?_ (test_imp ?_ ?_)))
  · exact (measurable_snd.comp ho) (Set.to_countable {x : ℤ | Offer l J (i.1 + x) _}).measurableSet
  · have he (ω : Ω) : (p o i ω).reward = (written o default default i 0).reward :=
      written_reward ..
    simp only [he]
    exact measurableSet_le ((hb J).sub_const _) measurable_const
  · have hm {c : Ω → Layer} (hc : Laid c) (M : Set ℤ) :
        MeasurableSet {ω | (p o i ω).site (c ω) ∈ M} :=
      site_test hX o i hc (Set.to_countable M).measurableSet
    exact (hm (Laid.const e) _).inter ((hm (Laid.const f) _).inter ((hm (Laid.const e) _).inter
      (test_forall fun m => test_imp (test_const (m ∈ i.2))
        (test_imp ((Laid.const e).le (post_laid hX m.1))
          (test_imp ((post_laid hX m.1).le (Laid.const f)) (hm (post_laid hX m.1) K))))))

end TetrominoDeposition.Exchange.Radii
