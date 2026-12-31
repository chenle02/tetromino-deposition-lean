/-
Le Chen. Extra WithBot measurable models: congruence, if-then-else and labels.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.WbMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical Cell

namespace WbMeas

variable {Ω : Type*} [MeasurableSpace Ω] {S : Set Ω}

def congr {F G : Ω → WithBot ℝ} (hf : WbMeas S F) (hFG : ∀ ω ∈ S, F ω = G ω) :
    WbMeas S G where
  botS := hf.botS
  valR := hf.valR
  bot_meas := hf.bot_meas
  val_meas := hf.val_meas
  bot_iff := fun ω hω => by rw [← hFG ω hω]; exact hf.bot_iff ω hω
  val_eq := fun ω hω => by rw [← hf.val_eq ω hω, hFG ω hω]

def iteW {C : Set Ω} (hCS : MeasurableSet (C ∩ S)) (hS : MeasurableSet S) {F1 F2 : Ω → WithBot ℝ}
    (h1 : WbMeas S F1) (h2 : WbMeas S F2) :
    WbMeas S (fun ω => if ω ∈ C then F1 ω else F2 ω) where
  botS := (C ∩ S ∩ h1.botS) ∪ (S ∩ (C ∩ S)ᶜ ∩ h2.botS)
  valR := fun ω => if ω ∈ C ∩ S then h1.valR ω else h2.valR ω
  bot_meas := (hCS.inter h1.bot_meas).union (((hS.inter hCS.compl)).inter h2.bot_meas)
  val_meas := Measurable.ite hCS h1.val_meas h2.val_meas
  bot_iff := by
    intro ω hωS
    by_cases hC : ω ∈ C <;>
      simp [hC, hωS, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, h1.bot_iff ω hωS, h2.bot_iff ω hωS]
  val_eq := by
    intro ω hωS
    by_cases hC : ω ∈ C <;> simp [hC, hωS, h1.val_eq ω hωS, h2.val_eq ω hωS]

lemma ltMeas {F G : Ω → WithBot ℝ} (hS : MeasurableSet S) (hf : WbMeas S F) (hg : WbMeas S G) :
    MeasurableSet {ω | ω ∈ S ∧ F ω < G ω} := by
  have heq : {ω | ω ∈ S ∧ F ω < G ω} =
      S ∩ ({ω | ω ∈ S ∧ G ω ≤ F ω})ᶜ := by
    ext ω
    by_cases hωS : ω ∈ S
    · simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      constructor
      · rintro ⟨-, hlt⟩
        exact ⟨hωS, fun hge => not_le_of_gt hlt hge.2⟩
      · rintro ⟨h1, hnot⟩
        by_cases hle : G ω ≤ F ω
        · exact (hnot (show ω ∈ {ω | ω ∈ S ∧ G ω ≤ F ω} from ⟨h1, hle⟩)).elim
        · exact ⟨h1, lt_of_not_ge hle⟩
    · simp [hωS]
  rw [heq]
  exact hS.inter (WbMeas.leMeas hS hg hf).compl

lemma neBotMeas {F : Ω → WithBot ℝ} (hS : MeasurableSet S) (hf : WbMeas S F) :
    MeasurableSet {ω | ω ∈ S ∧ F ω ≠ ⊥} := by
  have heq : {ω | ω ∈ S ∧ F ω ≠ ⊥} = S ∩ hf.botSᶜ := by
    ext ω
    by_cases hωS : ω ∈ S
    · simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      exact ⟨fun h => ⟨hωS, fun m => h.2 ((hf.bot_iff ω hωS).mpr m)⟩,
        fun h => ⟨hωS, fun m => h.2 ((hf.bot_iff ω hωS).mp m)⟩⟩
    · simp [hωS]
  rw [heq]
  exact hS.inter hf.bot_meas.compl

end WbMeas

lemma labA_set_meas {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) (y : ℤ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    MeasurableSet {ω | ω ∈ S ∧ PriceSample.labAt (N ω) (B ω) r hor l bp y = some true} := by
  have wmA := WbMeas.dAW hN hB r hor l y hS hg
  have wmJbp : WbMeas S (fun ω =>
      PriceSample.dJ (N ω) (B ω) r hor l y + (bp : WithBot ℝ)) :=
    WbMeas.addW (WbMeas.dJW hN hB r hor l y hS hg) (WbMeas.constW bp)
  have wmF := WbMeas.fArrW hN hB r hor l bp y hS hg
  have heq : {ω | ω ∈ S ∧ PriceSample.labAt (N ω) (B ω) r hor l bp y = some true} =
      {ω | ω ∈ S ∧ PriceSample.fArr (N ω) (B ω) r hor l bp y ≠ ⊥} ∩
      ({ω | ω ∈ S ∧ PriceSample.dA (N ω) (B ω) r hor l y <
        PriceSample.dJ (N ω) (B ω) r hor l y + (bp : WithBot ℝ)})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, PriceSample.labAt]
    by_cases hωS : ω ∈ S
    · by_cases hbot : PriceSample.fArr (N ω) (B ω) r hor l bp y = ⊥ <;>
        by_cases hlt : PriceSample.dA (N ω) (B ω) r hor l y <
          PriceSample.dJ (N ω) (B ω) r hor l y + (bp : WithBot ℝ) <;> simp [hbot, hlt, hωS]
    · simp [hωS]
  rw [heq]
  exact (WbMeas.neBotMeas hS wmF).inter (WbMeas.ltMeas hS wmA wmJbp).compl

lemma labJ_set_meas {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Bits}
    (hN : Measurable N) (hB : Measurable B) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) (y : ℤ)
    {S : Set Ω} (hS : MeasurableSet S) (hg : ∀ ω ∈ S, Graphical.good (N ω)) :
    MeasurableSet {ω | ω ∈ S ∧ PriceSample.labAt (N ω) (B ω) r hor l bp y = some false} := by
  have wmA := WbMeas.dAW hN hB r hor l y hS hg
  have wmJbp : WbMeas S (fun ω =>
      PriceSample.dJ (N ω) (B ω) r hor l y + (bp : WithBot ℝ)) :=
    WbMeas.addW (WbMeas.dJW hN hB r hor l y hS hg) (WbMeas.constW bp)
  have wmF := WbMeas.fArrW hN hB r hor l bp y hS hg
  have heq : {ω | ω ∈ S ∧ PriceSample.labAt (N ω) (B ω) r hor l bp y = some false} =
      {ω | ω ∈ S ∧ PriceSample.fArr (N ω) (B ω) r hor l bp y ≠ ⊥} ∩
      ({ω | ω ∈ S ∧ PriceSample.dA (N ω) (B ω) r hor l y <
        PriceSample.dJ (N ω) (B ω) r hor l y + (bp : WithBot ℝ)}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, PriceSample.labAt]
    by_cases hωS : ω ∈ S
    · by_cases hbot : PriceSample.fArr (N ω) (B ω) r hor l bp y = ⊥ <;>
        by_cases hlt : PriceSample.dA (N ω) (B ω) r hor l y <
          PriceSample.dJ (N ω) (B ω) r hor l y + (bp : WithBot ℝ) <;> simp [hbot, hlt, hωS]
    · simp [hωS]
  rw [heq]
  exact (WbMeas.neBotMeas hS wmF).inter (WbMeas.ltMeas hS wmA wmJbp)

end TetrominoDeposition.Exchange.PriceTable
