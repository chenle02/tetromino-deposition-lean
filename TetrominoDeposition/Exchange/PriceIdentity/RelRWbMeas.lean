/-
Le Chen. Measurability relative to a set G on which clocks are good, with global
measurable surrogates. RelMeas and RWbMeas never require G itself to be measurable.
Used to build a globally measurable Cell.insertion test function.
-/

module
public import TetrominoDeposition.Exchange.PriceTable.DoubleMeas
public import TetrominoDeposition.Exchange.PriceTable.JointPval
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

def RelMeas {X : Type*} [MeasurableSpace X] (G : Set X) (P : X → Prop) : Prop :=
  ∃ T : Set X, MeasurableSet T ∧ ∀ x ∈ G, (P x ↔ x ∈ T)

lemma relMeas_of_set {X : Type*} [MeasurableSpace X] (G : Set X) {S : Set X}
    (hS : MeasurableSet S) : RelMeas G (fun x => x ∈ S) :=
  ⟨S, hS, fun _ _ => Iff.rfl⟩

lemma RelMeas.congr {X : Type*} [MeasurableSpace X] {G : Set X} {P Q : X → Prop}
    (hP : RelMeas G P) (hPQ : ∀ x ∈ G, (P x ↔ Q x)) : RelMeas G Q := by
  obtain ⟨T, hTm, hT⟩ := hP
  exact ⟨T, hTm, fun x hx => (hPQ x hx).symm.trans (hT x hx)⟩

lemma RelMeas.not {X : Type*} [MeasurableSpace X] {G : Set X} {P : X → Prop}
    (hP : RelMeas G P) : RelMeas G (fun x => ¬ P x) := by
  obtain ⟨T, hTm, hT⟩ := hP
  refine ⟨Tᶜ, hTm.compl, fun x hx => ?_⟩
  rw [Set.mem_compl_iff]
  exact not_congr (hT x hx)

lemma RelMeas.and {X : Type*} [MeasurableSpace X] {G : Set X} {P Q : X → Prop}
    (hP : RelMeas G P) (hQ : RelMeas G Q) : RelMeas G (fun x => P x ∧ Q x) := by
  obtain ⟨T, hTm, hT⟩ := hP
  obtain ⟨U, hUm, hU⟩ := hQ
  refine ⟨T ∩ U, hTm.inter hUm, fun x hx => ?_⟩
  rw [Set.mem_inter_iff]
  exact and_congr (hT x hx) (hU x hx)

lemma RelMeas.or {X : Type*} [MeasurableSpace X] {G : Set X} {P Q : X → Prop}
    (hP : RelMeas G P) (hQ : RelMeas G Q) : RelMeas G (fun x => P x ∨ Q x) := by
  obtain ⟨T, hTm, hT⟩ := hP
  obtain ⟨U, hUm, hU⟩ := hQ
  refine ⟨T ∪ U, hTm.union hUm, fun x hx => ?_⟩
  rw [Set.mem_union]
  exact or_congr (hT x hx) (hU x hx)

lemma RelMeas.imp {X : Type*} [MeasurableSpace X] {G : Set X} {P Q : X → Prop}
    (hP : RelMeas G P) (hQ : RelMeas G Q) : RelMeas G (fun x => P x → Q x) :=
  (hP.not.or hQ).congr (fun x _ => imp_iff_not_or.symm)

lemma relMeas_ex {X : Type*} [MeasurableSpace X] {ι : Type*} [Countable ι]
    {G : Set X} {P : ι → X → Prop} (hP : ∀ i, RelMeas G (P i)) :
    RelMeas G (fun x => ∃ i, P i x) := by
  choose T hTm hT using hP
  refine ⟨⋃ i, T i, MeasurableSet.iUnion hTm, fun x hx => ?_⟩
  rw [Set.mem_iUnion]
  exact exists_congr (fun i => hT i x hx)

lemma relMeas_all {X : Type*} [MeasurableSpace X] {ι : Type*} [Countable ι]
    {G : Set X} {P : ι → X → Prop} (hP : ∀ i, RelMeas G (P i)) :
    RelMeas G (fun x => ∀ i, P i x) := by
  choose T hTm hT using hP
  refine ⟨⋂ i, T i, MeasurableSet.iInter hTm, fun x hx => ?_⟩
  rw [Set.mem_iInter]
  exact forall_congr' (fun i => hT i x hx)

structure RWbMeas {X : Type*} [MeasurableSpace X] (G : Set X) (F : X → WithBot ℝ) where
  botS : Set X
  valR : X → ℝ
  bot_meas : MeasurableSet botS
  val_meas : Measurable valR
  bot_iff : ∀ x ∈ G, (F x = ⊥ ↔ x ∈ botS)
  val_eq : ∀ x ∈ G, WithBot.unbotD 0 (F x) = valR x

namespace RWbMeas

variable {X : Type*} [MeasurableSpace X] {G : Set X}

def constW (r : ℝ) : RWbMeas G (fun _ => (↑r : WithBot ℝ)) where
  botS := ∅
  valR := fun _ => r
  bot_meas := MeasurableSet.empty
  val_meas := measurable_const
  bot_iff := by intro x _; simp
  val_eq := by intro x _; simp

def botW : RWbMeas G (fun _ => (⊥ : WithBot ℝ)) where
  botS := Set.univ
  valR := fun _ => 0
  bot_meas := MeasurableSet.univ
  val_meas := measurable_const
  bot_iff := by intro x _; simp
  val_eq := by intro x _; simp

def congr {F H : X → WithBot ℝ} (hf : RWbMeas G F) (hFH : ∀ x ∈ G, F x = H x) :
    RWbMeas G H where
  botS := hf.botS
  valR := hf.valR
  bot_meas := hf.bot_meas
  val_meas := hf.val_meas
  bot_iff := fun x hx => by rw [← hFH x hx]; exact hf.bot_iff x hx
  val_eq := fun x hx => by rw [← hf.val_eq x hx, hFH x hx]

def compInt {f : ℤ → X → WithBot ℝ} (kf : X → ℤ) (hkf : Measurable kf)
    (hm : ∀ k, RWbMeas G (f k)) :
    RWbMeas G (fun x => f (kf x) x) where
  botS := ⋃ k : ℤ, (kf ⁻¹' {k}) ∩ (hm k).botS
  valR x := (hm (kf x)).valR x
  bot_meas := MeasurableSet.iUnion fun k =>
    (hkf (measurableSet_singleton k)).inter (hm k).bot_meas
  val_meas := by
    apply measurable_of_Iic
    intro c
    have heq : (fun x => (hm (kf x)).valR x) ⁻¹' Set.Iic c =
        ⋃ k : ℤ, (kf ⁻¹' {k}) ∩ {x | (hm k).valR x ≤ c} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨kf x, rfl, h⟩
      · rintro ⟨k, hkx, hk⟩
        rw [← hkx] at hk
        exact hk
    rw [heq]
    exact MeasurableSet.iUnion fun k =>
      (hkf (measurableSet_singleton k)).inter ((hm k).val_meas measurableSet_Iic)
  bot_iff := by
    intro x hx
    constructor
    · intro h
      refine Set.mem_iUnion.mpr ⟨kf x, ?_⟩
      exact ⟨rfl, ((hm (kf x)).bot_iff x hx).mp h⟩
    · intro h
      obtain ⟨k, hk, hbot⟩ := Set.mem_iUnion.mp h
      have hkx : kf x = k := hk
      have hm1 := ((hm k).bot_iff x hx).mpr hbot
      rwa [← hkx] at hm1
  val_eq := by
    intro x hx
    exact (hm (kf x)).val_eq x hx

def limValR (V : ℕ → X → ℝ) (x : X) : ℝ :=
  Real.log ((⨆ k : ℕ, ⨅ m : ℕ, if k ≤ m then ENNReal.ofReal (Real.exp (V m x)) else ⊤).toReal)

lemma limValR_meas {V : ℕ → X → ℝ} (hV : ∀ m, Measurable (V m)) :
    Measurable (limValR V) := by
  have hE : Measurable (fun x : X => ⨆ k : ℕ, ⨅ m : ℕ,
      if k ≤ m then ENNReal.ofReal (Real.exp (V m x)) else ⊤) := by
    apply Measurable.iSup
    intro k
    apply Measurable.iInf
    intro m
    by_cases hkm : k ≤ m
    · rw [show (fun b : X => if k ≤ m then ENNReal.ofReal (Real.exp (V m b)) else ⊤) =
          (fun b : X => ENNReal.ofReal (Real.exp (V m b))) from by
            funext b; rw [ite_eq_left hkm]]
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hV m))
    · rw [show (fun b : X => if k ≤ m then ENNReal.ofReal (Real.exp (V m b)) else ⊤) =
          (fun _ : X => (⊤ : ℝ≥0∞)) from by
            funext b; rw [ite_eq_right hkm]]
      exact measurable_const
  exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp hE)

lemma limValR_eq {V : ℕ → ℝ} {v : ℝ} (hK : ∃ K, ∀ m, K ≤ m → V m = v) :
    Real.log ((⨆ k : ℕ, ⨅ m : ℕ, if k ≤ m then ENNReal.ofReal (Real.exp (V m)) else ⊤).toReal) = v := by
  obtain ⟨K, hK⟩ := hK
  have hinner (k : ℕ) : (⨅ m : ℕ, if k ≤ m then ENNReal.ofReal (Real.exp (V m)) else ⊤) ≤
      ENNReal.ofReal (Real.exp v) := by
    have h1 := iInf_le (fun m : ℕ => if k ≤ m then ENNReal.ofReal (Real.exp (V m)) else ⊤) (max k K)
    rw [ite_eq_left (le_max_left k K), hK (max k K) (le_max_right k K)] at h1
    exact h1
  have hE : (⨆ k : ℕ, ⨅ m : ℕ, if k ≤ m then ENNReal.ofReal (Real.exp (V m)) else ⊤) =
      ENNReal.ofReal (Real.exp v) := by
    apply le_antisymm
    · exact iSup_le (fun k => hinner k)
    · have hK_in : ENNReal.ofReal (Real.exp v) ≤
          (⨅ m : ℕ, if K ≤ m then ENNReal.ofReal (Real.exp (V m)) else ⊤) := by
        apply le_iInf
        intro m
        by_cases hm : K ≤ m
        · rw [ite_eq_left hm, hK m hm]
        · rw [ite_eq_right hm]; exact le_top
      exact hK_in.trans (le_iSup (fun k : ℕ => ⨅ m : ℕ, if k ≤ m then ENNReal.ofReal (Real.exp (V m)) else ⊤) K)
  rw [hE, ENNReal.toReal_ofReal (Real.exp_pos v).le, Real.log_exp]

def limW {Fm : ℕ → X → WithBot ℝ} {F : X → WithBot ℝ}
    (hm : ∀ m, RWbMeas G (Fm m))
    (hlim : ∀ x ∈ G, ∀ᶠ m in atTop, Fm m x = F x) :
    RWbMeas G F where
  botS := {x | ∀ᶠ m in atTop, x ∈ (hm m).botS}
  valR := limValR (fun m x => (hm m).valR x)
  bot_meas := PriceTable.WbMeas.measSet_evAtTop (fun m => (hm m).bot_meas)
  val_meas := limValR_meas (fun m => (hm m).val_meas)
  val_eq := by
    intro x hx
    have hev : ∀ᶠ m in atTop, (hm m).valR x = WithBot.unbotD 0 (F x) := by
      filter_upwards [hlim x hx] with m hmF
      rw [← hmF]
      exact ((hm m).val_eq x hx).symm
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
    exact (limValR_eq (V := fun m => (hm m).valR x) (v := WithBot.unbotD 0 (F x)) ⟨K, hK⟩).symm
  bot_iff := by
    intro x hx
    have heProp : ∀ᶠ m in atTop, (x ∈ (hm m).botS ↔ F x = ⊥) := by
      filter_upwards [hlim x hx] with m hmF
      exact ((hm m).bot_iff x hx).symm.trans (by rw [hmF])
    constructor
    · intro h
      filter_upwards [heProp] with m hm
      exact hm.mpr h
    · intro h
      obtain ⟨m, hm1, hm2⟩ := (h.and heProp).exists
      exact hm2.mp hm1

def piecesValR (Dom : ℕ → Set X) (V : ℕ → X → ℝ) (x : X) : ℝ :=
  Real.log ((⨅ k : ℕ, if x ∈ Dom k then ENNReal.ofReal (Real.exp (V k x)) else ⊤).toReal)

lemma piecesValR_meas (Dom : ℕ → Set X) (hDom : ∀ k, MeasurableSet (Dom k)) {V : ℕ → X → ℝ}
    (hV : ∀ k, Measurable (V k)) : Measurable (piecesValR Dom V) := by
  have hE : Measurable (fun x : X => ⨅ k : ℕ,
      if x ∈ Dom k then ENNReal.ofReal (Real.exp (V k x)) else ⊤) := by
    apply Measurable.iInf
    intro k
    apply Measurable.ite
    · exact hDom k
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hV k))
    · exact measurable_const
  exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp hE)

def piecesW (Dom : ℕ → Set X) (hDom : ∀ k, MeasurableSet (Dom k))
    (hcov : ∀ x ∈ G, ∃ k, x ∈ Dom k) {F : X → WithBot ℝ}
    (m : ∀ k, RWbMeas (G ∩ Dom k) F) : RWbMeas G F := by
  have hvalR : ∀ x ∈ G, piecesValR Dom (fun k y => (m k).valR y) x = WithBot.unbotD 0 (F x) := by
    intro x hx
    obtain ⟨k₀, hk₀⟩ := hcov x hx
    have hE : (⨅ k : ℕ, if x ∈ Dom k then ENNReal.ofReal (Real.exp ((m k).valR x)) else ⊤) =
        ENNReal.ofReal (Real.exp (WithBot.unbotD 0 (F x))) := by
      apply le_antisymm
      · have h1 := iInf_le (fun k : ℕ =>
          if x ∈ Dom k then ENNReal.ofReal (Real.exp ((m k).valR x)) else ⊤) k₀
        rw [ite_eq_left hk₀] at h1
        rw [← (m k₀).val_eq x ⟨hx, hk₀⟩] at h1
        exact h1
      · apply le_iInf
        intro k
        by_cases hk : x ∈ Dom k
        · rw [ite_eq_left hk, ← (m k).val_eq x ⟨hx, hk⟩]
        · rw [ite_eq_right hk]; exact le_top
    rw [piecesValR]
    rw [hE, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  exact
    { botS := ⋃ k : ℕ, Dom k ∩ (m k).botS
      valR := piecesValR Dom (fun k y => (m k).valR y)
      bot_meas := MeasurableSet.iUnion fun k => (hDom k).inter (m k).bot_meas
      val_meas := piecesValR_meas Dom hDom (fun k => (m k).val_meas)
      val_eq := fun x hx => (hvalR x hx).symm
      bot_iff := by
        intro x hx
        constructor
        · intro h
          obtain ⟨k, hk⟩ := hcov x hx
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          exact ⟨hk, ((m k).bot_iff x ⟨hx, hk⟩).mp h⟩
        · intro h
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
          have hk1 : x ∈ Dom k := hk.1
          have hk2 : x ∈ (m k).botS := hk.2
          exact ((m k).bot_iff x ⟨hx, hk1⟩).mpr hk2 }

lemma levTsum_eq_single {L : ℤ → Set X} (x : X) {q₀ : ℤ} (hx : x ∈ L q₀)
    (hun : ∀ q, x ∈ L q → q = q₀) :
    (∑' q : ℤ, if x ∈ L q then (q : ℝ) else 0) = (q₀ : ℝ) := by
  rw [tsum_eq_single q₀ (fun q' hq' => by
    rw [ite_eq_right (by intro hL; exact hq' (hun q' hL))])]
  rw [ite_eq_left hx]

lemma levTsum_eq_zero {L : ℤ → Set X} (x : X) (hno : ∀ q, x ∉ L q) :
    (∑' q : ℤ, if x ∈ L q then (q : ℝ) else 0) = 0 := by
  have hfun : (fun q : ℤ => if x ∈ L q then (q : ℝ) else 0) = fun _ : ℤ => (0:ℝ) := by
    funext q
    rw [ite_eq_right (hno q)]
  rw [hfun]
  exact tsum_zero

lemma levTsum_meas {L : ℤ → Set X} (hL : ∀ q, MeasurableSet (L q))
    (hdisj : ∀ q₁ q₂ : ℤ, q₁ ≠ q₂ → ∀ x : X, x ∈ L q₁ → x ∈ L q₂ → False) :
    Measurable (fun x : X => ∑' q : ℤ, if x ∈ L q then (q : ℝ) else 0) := by
  apply measurable_of_Iio
  intro c
  have hset : (fun x : X => ∑' q : ℤ, if x ∈ L q then (q : ℝ) else 0) ⁻¹' Set.Iio c =
      ({x : X | (0:ℝ) < c} ∩ (⋃ q : ℤ, L q)ᶜ) ∪ ⋃ q : ℤ, (L q ∩ {x : X | (q : ℝ) < c}) := by
    ext x
    rw [Set.mem_preimage, Set.mem_union]
    by_cases hex : ∃ q : ℤ, x ∈ L q
    · obtain ⟨q₀, hq₀⟩ := hex
      have hun : ∀ q, x ∈ L q → q = q₀ := by
        intro q hq
        by_contra hne
        exact hdisj q q₀ hne x hq hq₀
      have hval := levTsum_eq_single x hq₀ hun
      rw [hval]
      constructor
      · intro hlt
        exact Or.inr (Set.mem_iUnion.mpr ⟨q₀, ⟨hq₀, hlt⟩⟩)
      · intro h
        rcases h with hleft | hright
        · exact False.elim (hleft.2 (Set.mem_iUnion.mpr ⟨q₀, hq₀⟩))
        · obtain ⟨q, hmem⟩ := Set.mem_iUnion.mp hright
          obtain ⟨hqL, hqc⟩ := hmem
          have hqeq : q = q₀ := hun q hqL
          rw [hqeq] at hqc
          exact hqc
    · have hno : ∀ q, x ∉ L q := fun q hq => hex ⟨q, hq⟩
      have hval := levTsum_eq_zero x hno
      rw [hval]
      constructor
      · intro hlt
        apply Or.inl
        refine ⟨hlt, ?_⟩
        intro hxu
        exact hno _ (Set.mem_iUnion.mp hxu).choose_spec
      · intro h
        rcases h with hleft | hright
        · exact (hleft).1
        · obtain ⟨q, hmem⟩ := Set.mem_iUnion.mp hright
          exact absurd (hmem).1 (hno q)
  rw [hset]
  apply MeasurableSet.union
  · apply MeasurableSet.inter
    · by_cases h0 : (0:ℝ) < c
      · rw [show {x : X | (0:ℝ) < c} = Set.univ by ext y; simp [h0]]
        exact MeasurableSet.univ
      · rw [show {x : X | (0:ℝ) < c} = (∅ : Set X) by ext y; simp [h0]]
        exact MeasurableSet.empty
    · exact (MeasurableSet.iUnion hL).compl
  · refine MeasurableSet.iUnion (fun q => (hL q).inter ?_)
    by_cases hqc : (q : ℝ) < c
    · rw [show {x : X | (q:ℝ) < c} = Set.univ by ext y; simp [hqc]]
      exact MeasurableSet.univ
    · rw [show {x : X | (q:ℝ) < c} = (∅ : Set X) by ext y; simp [hqc]]
      exact MeasurableSet.empty

end RWbMeas

end TetrominoDeposition.Exchange.PriceIdentity
