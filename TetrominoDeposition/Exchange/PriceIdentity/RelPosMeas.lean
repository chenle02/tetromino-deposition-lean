/-
Le Chen. RelMeas values of passage and posA / posJ on G. All set builders are
globally measurable; good (n x) is used only for x in G.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.RelPvalWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable PriceTable.DoubleRing

lemma relMeas_const {X : Type*} [MeasurableSpace X] {G : Set X} (P : Prop) :
    RelMeas G (fun _ : X => P) := by
  classical
  by_cases hP : P
  · exact ⟨Set.univ, MeasurableSet.univ, fun x _ => by simp [hP]⟩
  · exact ⟨∅, MeasurableSet.empty, fun x _ => by simp [hP]⟩

lemma relMeas_disc {X : Type*} [MeasurableSpace X] {G : Set X} {γ : Type*} [Countable γ]
    {F : X → γ} (h : ∀ v, RelMeas G (fun x => F x = v)) (p : γ → Prop) :
    RelMeas G (fun x => p (F x)) := by
  have hex := relMeas_ex (fun v => (h v).and (relMeas_const (p v)))
  apply hex.congr
  intro x _
  constructor
  · rintro ⟨v, hF, hp⟩
    rw [hF]
    exact hp
  · intro hp
    exact ⟨F x, rfl, hp⟩

lemma rel_sup_value {X : Type*} [MeasurableSpace X] {G : Set X} {Z : X → Set ℤ}
    (h : ∀ k, RelMeas G (fun x => k ∈ Z x)) (m : ℤ) :
    RelMeas G (fun x => sSup (Z x) = m) := by
  have h1 : RelMeas G (fun x => m ∈ Z x ∧ ∀ k, k ∈ Z x → k ≤ m) :=
    (h m).and (relMeas_all (fun k => (h k).imp (relMeas_const (k ≤ m))))
  have h2a : RelMeas G (fun x => ∀ k, ¬ k ∈ Z x) :=
    relMeas_all (fun k => (h k).not)
  have h2b : RelMeas G (fun x => ∀ K : ℤ, ∃ k, k ∈ Z x ∧ K < k) :=
    relMeas_all (fun K => relMeas_ex (fun k => (h k).and (relMeas_const (K < k))))
  have hR : RelMeas G (fun x =>
      (m ∈ Z x ∧ ∀ k, k ∈ Z x → k ≤ m) ∨
        (((∀ k, ¬ k ∈ Z x) ∨ ∀ K : ℤ, ∃ k, k ∈ Z x ∧ K < k) ∧ m = 0)) :=
    h1.or ((h2a.or h2b).and (relMeas_const (m = 0)))
  apply hR.congr
  intro x _
  apply Iff.symm
  by_cases hne : (Z x).Nonempty
  · by_cases hb : BddAbove (Z x)
    · constructor
      · rintro rfl
        exact Or.inl ⟨Int.csSup_mem hne hb, fun k hk => le_csSup hb hk⟩
      · rintro (⟨h1', h2'⟩ | ⟨h1' | h1', -⟩)
        · exact IsGreatest.csSup_eq ⟨h1', fun k hk => h2' k hk⟩
        · obtain ⟨k, hk⟩ := hne
          exact absurd hk (h1' k)
        · obtain ⟨K, hK⟩ := hb
          obtain ⟨k, hk, hlt⟩ := h1' K
          exact absurd (hK hk) (not_le.mpr hlt)
    · rw [Int.csSup_of_not_bddAbove hb]
      constructor
      · rintro rfl
        refine Or.inr ⟨Or.inr fun K => ?_, rfl⟩
        by_contra hK
        push Not at hK
        exact hb ⟨K, fun k hk => hK k hk⟩
      · rintro (⟨-, h2'⟩ | ⟨-, h2'⟩)
        · exact absurd ⟨m, fun k hk => h2' k hk⟩ hb
        · exact h2'.symm
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp [eq_comm]

lemma rel_top_value {X : Type*} [MeasurableSpace X] {G : Set X} {Z : X → Set ℤ}
    (h : ∀ k, RelMeas G (fun x => k ∈ Z x)) (v : WithBot ℤ) :
    RelMeas G (fun x => top (Z x) = v) := by
  have hne : RelMeas G (fun x => (Z x).Nonempty) := relMeas_ex h
  have hs : RelMeas G (fun x => ((sSup (Z x) : ℤ) : WithBot ℤ) = v) :=
    relMeas_disc (fun m => rel_sup_value h m) (fun m => ((m : ℤ) : WithBot ℤ) = v)
  have hR : RelMeas G (fun x =>
      ((Z x).Nonempty ∧ ((sSup (Z x) : ℤ) : WithBot ℤ) = v) ∨ (¬ (Z x).Nonempty ∧ ⊥ = v)) :=
    (hne.and hs).or (hne.not.and (relMeas_const (⊥ = v)))
  apply hR.congr
  intro x _
  unfold PriceTable.DoubleRing.top
  by_cases hx : (Z x).Nonempty <;> simp [hx]

lemma passage_val_rel {X : Type*} [MeasurableSpace X] {G : Set X}
    {n : X → Counts} {b : X → Bits} {s t : X → Time} {x y : ℤ}
    (h : RWbMeas G (fun ω => PriceSample.pval (n ω) (b ω) (s ω) (t ω) x y)) (v : WithBot ℤ) :
    RelMeas G (fun ω => passage (n ω) (marks (b ω)) (s ω) (t ω) x y = v) := by
  have hbmeas : RelMeas G (fun ω => passage (n ω) (marks (b ω)) (s ω) (t ω) x y = ⊥) :=
    (relMeas_of_set G h.bot_meas).congr (fun ω hω =>
      ((h.bot_iff ω hω).symm.trans (PriceTable.WbMeas.pval_bot_iff _ _ _ _ x y)))
  cases v with
  | bot => exact hbmeas
  | coe k =>
      have hR : RelMeas G (fun ω =>
          ¬ (ω ∈ h.botS) ∧ h.valR ω = (k : ℝ)) :=
        (relMeas_of_set G h.bot_meas).not.and
          (relMeas_of_set G (measurableSet_eq_fun h.val_meas measurable_const))
      apply hR.congr
      intro ω hω
      have hbotS : (ω ∈ h.botS ↔ passage (n ω) (marks (b ω)) (s ω) (t ω) x y = ⊥) :=
        (h.bot_iff ω hω).symm.trans (PriceTable.WbMeas.pval_bot_iff _ _ _ _ x y)
      have hv := h.val_eq ω hω
      rw [PriceTable.WbMeas.unbot_pval_eq] at hv
      cases hps : passage (n ω) (marks (b ω)) (s ω) (t ω) x y with
      | bot =>
          have hmem : ω ∈ h.botS := hbotS.mpr hps
          have hval0 : h.valR ω = 0 := by rw [← hv, hps]; simp
          constructor
          · rintro ⟨hnb, -⟩
            exact absurd hmem hnb
          · intro heq
            exact absurd heq (by simp)
      | coe q =>
          have hnb : ω ∉ h.botS := by
            intro hmem
            have he := hbotS.mp hmem
            rw [hps] at he
            exact WithBot.coe_ne_bot he
          have hvq : (q : ℝ) = h.valR ω := by rw [← hv, hps]; simp
          constructor
          · rintro ⟨-, hval⟩
            have hqk : q = k := by exact_mod_cast (hvq.trans hval)
            rw [hqk]
          · intro hqk
            have hqk' : q = k := by exact_mod_cast hqk
            refine ⟨hnb, ?_⟩
            have hreal : (q : ℝ) = (k : ℝ) := by exact_mod_cast hqk'
            exact hvq.symm.trans hreal

def RelValues {X : Type*} [MeasurableSpace X] (G : Set X) (n : X → Counts) (b : X → Bits)
    (s t : X → Time) : Prop :=
  ∀ (x y : ℤ) (v : WithBot ℤ),
    RelMeas G (fun ω => passage (n ω) (marks (b ω)) (s ω) (t ω) x y = v)

lemma values_fixed_rel {X : Type*} [MeasurableSpace X] {G : Set X}
    {N : X → Counts} {B : X → Bits} (hN : Measurable N) (hB : Measurable B)
    (hg : ∀ ω ∈ G, Graphical.good (N ω)) (s t : Time) :
    RelValues G N B (fun _ => s) (fun _ => t) := by
  intro x y v
  rcases le_or_gt s t with hst | hst
  · exact passage_val_rel (RWbMeas.pvalW_all_rel hN hB s t x y hg).some v
  · have hlt : t < s := hst
    have hconst : RelMeas G (fun ω => (if x = y then (0 : WithBot ℤ) else ⊥) = v) :=
      relMeas_const _
    apply hconst.congr
    intro ω _
    rw [passage_lt hlt]

lemma values_to_rel {X : Type*} [MeasurableSpace X] {G : Set X}
    {N : X → Counts} {B : X → Bits} (hN : Measurable N) (hB : Measurable B)
    (hg : ∀ ω ∈ G, Graphical.good (N ω)) {f : X → ℝ} (hf : Measurable f) :
    RelValues G N B (fun _ => 0) (fun ω => (f ω).toNNReal) := by
  intro x y v
  exact passage_val_rel (RWbMeas.pvalLWindowJ_rel hN hB hf x y hg) v

lemma values_from_rel {X : Type*} [MeasurableSpace X] {G : Set X}
    {N : X → Counts} {B : X → Bits} (hN : Measurable N) (hB : Measurable B)
    (hg : ∀ ω ∈ G, Graphical.good (N ω)) {f : X → ℝ} (hf : Measurable f) (t : Time) :
    RelValues G N B (fun ω => (f ω).toNNReal) (fun _ => t) := by
  intro x y v
  exact passage_val_rel (RWbMeas.pvalRWindowJ_rel hN hB hf t (t:ℝ) rfl t.coe_nonneg x y hg) v

lemma rel_best_value {X : Type*} [MeasurableSpace X] {G : Set X}
    {f : X → ℤ → WithBot ℤ} (h : ∀ y v, RelMeas G (fun x => f x y = v))
    (v : WithBot ℤ) : RelMeas G (fun x => best (f x) = v) := by
  have hk : ∀ k : ℤ, RelMeas G (fun x => ∃ y, f x y = (k : WithBot ℤ)) :=
    fun k => relMeas_ex (fun y => h y k)
  have hc : RelMeas G (fun x => (∃ k : ℤ, ∃ y, f x y = (k : WithBot ℤ)) ∧
      ∃ K : ℤ, ∀ k : ℤ, (∃ y, f x y = (k : WithBot ℤ)) → k ≤ K) :=
    (relMeas_ex hk).and (relMeas_ex (fun K => relMeas_all (fun k =>
      (hk k).imp (relMeas_const (k ≤ K)))))
  have hs := relMeas_disc (rel_sup_value (Z := fun x => {k : ℤ | ∃ y, f x y = (k : WithBot ℤ)})
      (fun m => hk m))
    (fun m => (m : WithBot ℤ) = v)
  have hR : RelMeas G (fun x =>
      ((∃ k : ℤ, ∃ y, f x y = (k : WithBot ℤ)) ∧
        ∃ K : ℤ, ∀ k : ℤ, (∃ y, f x y = (k : WithBot ℤ)) → k ≤ K) ∧
        ((sSup {k : ℤ | ∃ y, f x y = (k : WithBot ℤ)} : ℤ) : WithBot ℤ) = v ∨
      (¬ ((∃ k : ℤ, ∃ y, f x y = (k : WithBot ℤ)) ∧
        ∃ K : ℤ, ∀ k : ℤ, (∃ y, f x y = (k : WithBot ℤ)) → k ≤ K) ∧ ⊥ = v)) :=
    (hc.and hs).or (hc.not.and (relMeas_const (⊥ = v)))
  apply hR.congr
  intro x _
  unfold best
  by_cases hx : (∃ k : ℤ, ∃ y, f x y = (k : WithBot ℤ)) ∧
      ∃ K : ℤ, ∀ k : ℤ, (∃ y, f x y = (k : WithBot ℤ)) → k ≤ K
  · rw [ite_eq_left hx]
    constructor
    · rintro (h1 | h2)
      · exact h1.2
      · exact False.elim (h2.1 hx)
    · intro hc'
      exact Or.inl ⟨hx, hc'⟩
  · rw [ite_eq_right hx]
    constructor
    · rintro (h1 | h2)
      · exact False.elim (hx h1.1)
      · exact h2.2
    · intro hd
      exact Or.inr ⟨hx, hd⟩

lemma free_value_rel {X : Type*} [MeasurableSpace X] {G : Set X}
    {n : X → Counts} {b : X → Bits} {hor : Time}
    (h0 : RelValues G n b (fun _ => 0) (fun _ => hor)) (i : ℤ) (v : WithBot ℤ) :
    RelMeas G (fun x => best (fun y => passage (n x) (marks (b x)) 0 hor y i) = v) :=
  rel_best_value (fun y v => h0 y i v) v

lemma relPosJ_value {X : Type*} [MeasurableSpace X] {G : Set X}
    {n : X → Counts} {b : X → Bits} {hor : Time} {l : Ordered.Offers} {τ : X → Time}
    (h0 : RelValues G n b (fun _ => 0) (fun _ => hor))
    (h1 : RelValues G n b (fun _ => 0) τ) (h2 : RelValues G n b τ (fun _ => hor)) (m : ℤ) :
    RelMeas G (fun x => PriceSample.posJ (n x) (b x) hor l (τ x) = m) := by
  unfold PriceSample.posJ
  refine rel_sup_value (fun w => ?_) m
  apply relMeas_ex
  intro y
  have h := relMeas_disc (γ := WithBot ℤ × WithBot ℤ × WithBot ℤ)
    (F := fun x => (passage (n x) (marks (b x)) 0 (τ x) y w,
      passage (n x) (marks (b x)) (τ x) hor w l.j,
      best (fun y => passage (n x) (marks (b x)) 0 hor y l.j)))
    (fun v => by
      simp only [Prod.ext_iff]
      exact (h1 y w _).and ((h2 w l.j _).and (free_value_rel h0 l.j _)))
    (fun v => PriceTable.DoubleRing.real v.1 + PriceTable.DoubleRing.real v.2.1 =
      PriceTable.DoubleRing.real v.2.2)
  simpa only [PriceSample.mJBot, PriceTable.DoubleRing.sMax_eq, PriceTable.DoubleRing.pval_eq] using h

lemma relPosA_value {X : Type*} [MeasurableSpace X] {G : Set X}
    {n : X → Counts} {b : X → Bits} {hor : Time} {l : Ordered.Offers} {τ : X → Time}
    (h0 : RelValues G n b (fun _ => 0) (fun _ => hor))
    (h1 : RelValues G n b (fun _ => 0) τ) (h2 : RelValues G n b τ (fun _ => hor)) (m : ℤ) :
    RelMeas G (fun x => PriceSample.posA (n x) (b x) hor l (τ x) = m) := by
  unfold PriceSample.posA
  refine rel_sup_value (fun w => ?_) m
  apply relMeas_ex
  intro k
  apply relMeas_ex
  intro y
  have h := relMeas_disc (γ := WithBot ℤ × WithBot ℤ × (Fin l.size → WithBot ℤ))
    (F := fun x => (passage (n x) (marks (b x)) 0 (τ x) y w,
      passage (n x) (marks (b x)) (τ x) hor w (l.site k),
      fun i => best (fun y => passage (n x) (marks (b x)) 0 hor y (l.site i))))
    (fun v => by
      simp only [Prod.ext_iff, funext_iff]
      exact (h1 y w _).and ((h2 w (l.site k) _).and
        (relMeas_all (fun i => free_value_rel h0 (l.site i) _))))
    (fun v => ((l.offer k : ℝ) : WithBot ℝ) + PriceTable.DoubleRing.real v.1 +
        PriceTable.DoubleRing.real v.2.1 =
      Finset.univ.sup (fun i => ((l.offer i : ℝ) : WithBot ℝ) + PriceTable.DoubleRing.real (v.2.2 i)))
  simpa only [PriceSample.mABot, PriceTable.DoubleRing.sMax_eq, PriceTable.DoubleRing.pval_eq] using h

end TetrominoDeposition.Exchange.PriceIdentity
