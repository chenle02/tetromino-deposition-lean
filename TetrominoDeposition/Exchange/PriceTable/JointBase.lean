/-
Le Chen. Generic combinators for WithBot measurable models on parameter spaces.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.GValMeas
public import TetrominoDeposition.Exchange.PriceTable.MeasUtil

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

namespace WbMeas

variable {X : Type*} [MeasurableSpace X] {S : Set X}

def pull {Y : Type*} [MeasurableSpace Y] {T : Set Y} {G : Y → WithBot ℝ}
    (π : X → Y) (hπ : Measurable π) (w : WbMeas T G) :
    WbMeas (π ⁻¹' T) (fun x => G (π x)) where
  botS := π ⁻¹' w.botS
  valR := fun x => w.valR (π x)
  bot_meas := w.bot_meas.preimage hπ
  val_meas := w.val_meas.comp hπ
  bot_iff := fun x hx => w.bot_iff (π x) hx
  val_eq := fun x hx => w.val_eq (π x) hx

def constFun {c : X → ℝ} (hc : Measurable c) :
    WbMeas S (fun x => (↑(c x) : WithBot ℝ)) where
  botS := ∅
  valR := c
  bot_meas := MeasurableSet.empty
  val_meas := hc
  bot_iff := by intro x _; simp
  val_eq := by intro x _; simp

lemma measSet_evAtTop {B : ℕ → Set X} (hB : ∀ m, MeasurableSet (B m)) :
    MeasurableSet {x | ∀ᶠ m in atTop, x ∈ B m} := by
  have heq : {x | ∀ᶠ m in atTop, x ∈ B m} =
      ⋃ M : ℕ, ⋂ m : ℕ, (if M ≤ m then B m else Set.univ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    rw [Filter.eventually_atTop]
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨M, fun m => ?_⟩
      by_cases hm : M ≤ m
      · simp only [hm, ite_true]
        exact hM m hm
      · simp only [hm, ite_false, Set.mem_univ]
    · rintro ⟨M, hM⟩
      refine ⟨M, fun m hm => ?_⟩
      have hm' := hM m
      simp only [hm, ite_true] at hm'
      exact hm'
  rw [heq]
  exact MeasurableSet.iUnion fun M => MeasurableSet.iInter fun m => by
    by_cases hm : M ≤ m
    · simp only [hm, ite_true]
      exact hB m
    · simp only [hm, ite_false]
      exact MeasurableSet.univ

def compInt {f : ℤ → X → WithBot ℝ} (kf : X → ℤ) (hkf : Measurable kf)
    (hm : ∀ k, WbMeas S (f k)) :
    WbMeas S (fun x => f (kf x) x) where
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

def limW {Fm : ℕ → X → WithBot ℝ} {F : X → WithBot ℝ}
    (hS : MeasurableSet S) (hm : ∀ m, WbMeas S (Fm m))
    (hlim : ∀ x ∈ S, ∀ᶠ m in atTop, Fm m x = F x) :
    WbMeas S F := by
  have hVeq (x : X) (hx : x ∈ S) :
      {c' : ℝ | ∀ᶠ m in atTop, (hm m).valR x ≤ c'} = Set.Ici (WithBot.unbotD 0 (F x)) := by
    ext c'
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    have he : ∀ᶠ m in atTop, (hm m).valR x = WithBot.unbotD 0 (F x) := by
      filter_upwards [hlim x hx] with m hmF
      rw [← hmF]
      exact ((hm m).val_eq x hx).symm
    constructor
    · intro h
      obtain ⟨m, h1, h2⟩ := (h.and he).exists
      rw [← h2]
      exact h1
    · intro hc
      filter_upwards [he] with m hm2
      rw [hm2]
      exact hc
  have hvalS (x : X) (hx : x ∈ S) :
      sInf {c' : ℝ | ∀ᶠ m in atTop, (hm m).valR x ≤ c'} = WithBot.unbotD 0 (F x) := by
    rw [hVeq x hx, csInf_Ici]
  have hmemV (x : X) (hx : x ∈ S) (c : ℝ) :
      (∀ᶠ m in atTop, (hm m).valR x ≤ c) ↔ WithBot.unbotD 0 (F x) ≤ c :=
    Set.ext_iff.mp (hVeq x hx) c
  refine
    { botS := {x | ∀ᶠ m in atTop, x ∈ (hm m).botS}
      valR := fun x => if x ∈ S then sInf {c' : ℝ | ∀ᶠ m in atTop, (hm m).valR x ≤ c'} else 0
      bot_meas := measSet_evAtTop fun m => (hm m).bot_meas
      val_meas := ?_
      bot_iff := ?_
      val_eq := by intro x hx; rw [ite_eq_left hx]; exact (hvalS x hx).symm }
  · apply measurable_of_Iic
    intro c
    have hVm : MeasurableSet {x | ∀ᶠ m in atTop, (hm m).valR x ≤ c} :=
      measSet_evAtTop (fun m => measurableSet_le (hm m).val_meas measurable_const)
    have heq : (fun x => if x ∈ S then sInf {c' : ℝ | ∀ᶠ m in atTop, (hm m).valR x ≤ c'} else 0) ⁻¹'
        Set.Iic c =
        (S ∩ {x | ∀ᶠ m in atTop, (hm m).valR x ≤ c}) ∪ (if (0:ℝ) ≤ c then Sᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ S
      · rw [Set.mem_preimage, Set.mem_Iic, ite_eq_left hx, hvalS x hx, Set.mem_union]
        have hR : x ∈ (if (0:ℝ) ≤ c then Sᶜ else ∅) ↔ False := by
          by_cases hc : (0:ℝ) ≤ c <;> simp [hx, hc]
        rw [hR, or_false]
        constructor
        · intro h
          exact ⟨hx, (hmemV x hx c).mpr h⟩
        · intro h
          exact (hmemV x hx c).mp h.2
      · by_cases hc : (0:ℝ) ≤ c
        · simp [hx, hc]
        · simp [hx, hc]
    rw [heq]
    exact (hS.inter hVm).union (by by_cases hc : (0:ℝ) ≤ c <;> simp [hc, hS.compl])
  · intro x hx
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

def piecesW (hS : MeasurableSet S) (Dom : ℕ → Set X) (hDom : ∀ k, MeasurableSet (Dom k))
    (hcov : ∀ x ∈ S, ∃ k, x ∈ Dom k) {F : X → WithBot ℝ}
    (m : ∀ k, WbMeas (S ∩ Dom k) F) :
    WbMeas S F := by
  have hVeq (x : X) (hx : x ∈ S) :
      {c' : ℝ | ∃ k, x ∈ S ∩ Dom k ∧ (m k).valR x ≤ c'} =
        Set.Ici (WithBot.unbotD 0 (F x)) := by
    ext c'
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨k, hk, hle⟩
      have hv := (m k).val_eq x hk
      linarith
    · intro hc
      obtain ⟨k, hk⟩ := hcov x hx
      refine ⟨k, ⟨hx, hk⟩, ?_⟩
      have hv := (m k).val_eq x (show x ∈ S ∩ Dom k from ⟨hx, hk⟩)
      linarith
  have hvalS (x : X) (hx : x ∈ S) :
      sInf {c' : ℝ | ∃ k, x ∈ S ∩ Dom k ∧ (m k).valR x ≤ c'} =
        WithBot.unbotD 0 (F x) := by
    rw [hVeq x hx, csInf_Ici]
  have hmemV (x : X) (hx : x ∈ S) (c : ℝ) :
      (∃ k, x ∈ S ∩ Dom k ∧ (m k).valR x ≤ c) ↔ WithBot.unbotD 0 (F x) ≤ c :=
    Set.ext_iff.mp (hVeq x hx) c
  have hVm (c : ℝ) : MeasurableSet {x | ∃ k, x ∈ S ∩ Dom k ∧ (m k).valR x ≤ c} := by
    have heqU : {x | ∃ k, x ∈ S ∩ Dom k ∧ (m k).valR x ≤ c} =
        ⋃ k : ℕ, (S ∩ Dom k) ∩ {x | (m k).valR x ≤ c} := by
      ext x
      constructor
      · rintro ⟨k, hk, hle⟩
        exact Set.mem_iUnion.mpr ⟨k, ⟨hk, hle⟩⟩
      · intro h
        obtain ⟨k, hk, hle⟩ := Set.mem_iUnion.mp h
        exact ⟨k, hk, hle⟩
    rw [heqU]
    exact MeasurableSet.iUnion fun k =>
      (hS.inter (hDom k)).inter (measurableSet_le (m k).val_meas measurable_const)
  refine
    { botS := ⋃ k : ℕ, (S ∩ Dom k) ∩ (m k).botS
      valR := fun x => if x ∈ S then sInf {c' : ℝ | ∃ k, x ∈ S ∩ Dom k ∧ (m k).valR x ≤ c'} else 0
      bot_meas := MeasurableSet.iUnion fun k => (hS.inter (hDom k)).inter (m k).bot_meas
      val_meas := ?_
      bot_iff := ?_
      val_eq := by intro x hx; rw [ite_eq_left hx]; exact (hvalS x hx).symm }
  · apply measurable_of_Iic
    intro c
    have heq : (fun x => if x ∈ S then sInf {c' : ℝ | ∃ k, x ∈ S ∩ Dom k ∧ (m k).valR x ≤ c'} else 0) ⁻¹'
        Set.Iic c =
        (S ∩ {x | ∃ k, x ∈ S ∩ Dom k ∧ (m k).valR x ≤ c}) ∪ (if (0:ℝ) ≤ c then Sᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ S
      · rw [Set.mem_preimage, Set.mem_Iic, ite_eq_left hx, hvalS x hx, Set.mem_union]
        have hR : x ∈ (if (0:ℝ) ≤ c then Sᶜ else ∅) ↔ False := by
          by_cases hc : (0:ℝ) ≤ c <;> simp [hx, hc]
        rw [hR, or_false]
        constructor
        · intro h
          exact ⟨hx, (hmemV x hx c).mpr h⟩
        · intro h
          exact (hmemV x hx c).mp h.2
      · by_cases hc : (0:ℝ) ≤ c
        · simp [hx, hc]
        · simp [hx, hc]
    rw [heq]
    exact (hS.inter (hVm c)).union (by by_cases hc : (0:ℝ) ≤ c <;> simp [hc, hS.compl])
  · intro x hx
    constructor
    · intro h
      obtain ⟨k, hk⟩ := hcov x hx
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      exact ⟨⟨hx, hk⟩, ((m k).bot_iff x ⟨hx, hk⟩).mp h⟩
    · intro h
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      have hk1 : x ∈ S ∩ Dom k := hk.1
      have hk2 : x ∈ (m k).botS := hk.2
      exact ((m k).bot_iff x hk1).mpr hk2

end WbMeas

end TetrominoDeposition.Exchange.PriceTable
