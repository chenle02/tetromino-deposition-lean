/-
Le Chen. Relative WithBot measurable models on a set G that need not itself be
measurable: finite combinators, comparisons, and discrete integer-valued fields.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.RelPvalWindow
public import TetrominoDeposition.Exchange.PriceIdentity.RelPosMeas
public import TetrominoDeposition.Exchange.PriceIdentity.BridgeMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

namespace RWbMeas

variable {X : Type*} [MeasurableSpace X] {G : Set X}

def wbConstW (v : WithBot ℝ) : RWbMeas G (fun _ => v) := by
  cases v with
  | bot =>
    exact
      { botS := Set.univ
        valR := fun _ => 0
        bot_meas := MeasurableSet.univ
        val_meas := measurable_const
        bot_iff := by intro x _; simp
        val_eq := by intro x _; simp }
  | coe r => exact constW r

def addW {F H : X → WithBot ℝ} (hf : RWbMeas G F) (hg : RWbMeas G H) :
    RWbMeas G (fun x => F x + H x) where
  botS := hf.botS ∪ hg.botS
  valR := fun x => if x ∈ hf.botS ∪ hg.botS then 0 else hf.valR x + hg.valR x
  bot_meas := hf.bot_meas.union hg.bot_meas
  val_meas := Measurable.ite (hf.bot_meas.union hg.bot_meas) measurable_const
    (hf.val_meas.add hg.val_meas)
  bot_iff := by
    intro x hx
    rw [WbMeas.add_bot_iff, Set.mem_union]
    exact or_congr (hf.bot_iff x hx) (hg.bot_iff x hx)
  val_eq := by
    intro x hx
    simp only [WbMeas.add_unbot, Set.mem_union, hf.bot_iff x hx, hg.bot_iff x hx,
      hf.val_eq x hx, hg.val_eq x hx]

def maxW {F H : X → WithBot ℝ} (hf : RWbMeas G F) (hg : RWbMeas G H) :
    RWbMeas G (fun x => max (F x) (H x)) where
  botS := hf.botS ∩ hg.botS
  valR := fun x => if x ∈ hf.botS ∩ hg.botS then 0
    else if x ∈ hf.botS then hg.valR x
    else if x ∈ hg.botS then hf.valR x else max (hf.valR x) (hg.valR x)
  bot_meas := hf.bot_meas.inter hg.bot_meas
  val_meas := by
    apply Measurable.ite (hf.bot_meas.inter hg.bot_meas) measurable_const
    apply Measurable.ite hf.bot_meas hg.val_meas
    apply Measurable.ite hg.bot_meas hf.val_meas
    exact hf.val_meas.max hg.val_meas
  bot_iff := by
    intro x hx
    rw [WbMeas.max_bot_iff, Set.mem_inter_iff]
    exact and_congr (hf.bot_iff x hx) (hg.bot_iff x hx)
  val_eq := by
    intro x hx
    simp only [WbMeas.max_unbot, Set.mem_inter_iff, hf.bot_iff x hx, hg.bot_iff x hx,
      hf.val_eq x hx, hg.val_eq x hx]

lemma finSupW {ι : Type*} [DecidableEq ι] (s : Finset ι) {F : ι → X → WithBot ℝ}
    (hF : ∀ i, RWbMeas G (F i)) :
    Nonempty (RWbMeas G (fun x => s.sup (fun i => F i x))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨botW (G := G) |>.congr ?_⟩
      intro x _
      simp
  | insert a s ha ih =>
      obtain ⟨iw⟩ := ih
      refine ⟨(maxW (hF a) iw).congr ?_⟩
      intro x _
      simp [Finset.sup_insert]

def leRelSet {F H : X → WithBot ℝ} (hf : RWbMeas G F) (hg : RWbMeas G H) : Set X :=
  hf.botS ∪ (hg.botSᶜ ∩ {x | hf.valR x ≤ hg.valR x})

lemma leRelSet_meas {F H : X → WithBot ℝ} (hf : RWbMeas G F) (hg : RWbMeas G H) :
    MeasurableSet (leRelSet hf hg) :=
  hf.bot_meas.union (hg.bot_meas.compl.inter (measurableSet_le hf.val_meas hg.val_meas))

lemma leRel {F H : X → WithBot ℝ} (hf : RWbMeas G F) (hg : RWbMeas G H) :
    RelMeas G (fun x => F x ≤ H x) := by
  refine ⟨leRelSet hf hg, leRelSet_meas hf hg, ?_⟩
  intro x hx
  dsimp only [leRelSet]
  rw [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, WbMeas.wb_le_iff]
  constructor
  · rintro (hb | ⟨hb, hv⟩)
    · left
      exact (hf.bot_iff x hx).mp hb
    · right
      refine ⟨fun m => hb ((hg.bot_iff x hx).mpr m), ?_⟩
      change hf.valR x ≤ hg.valR x
      rw [← hf.val_eq x hx, ← hg.val_eq x hx]
      exact hv
  · rintro (h1 | ⟨h2, hv⟩)
    · left
      exact (hf.bot_iff x hx).mpr h1
    · right
      refine ⟨?_, ?_⟩
      · intro hb
        exact h2 ((hg.bot_iff x hx).mp hb)
      · change hf.valR x ≤ hg.valR x at hv
        rw [hf.val_eq x hx, hg.val_eq x hx]
        exact hv

lemma ltRel {F H : X → WithBot ℝ} (hf : RWbMeas G F) (hg : RWbMeas G H) :
    RelMeas G (fun x => F x < H x) :=
  (leRel hg hf).not.congr (fun _ _ => not_le)

lemma neBotRel {F : X → WithBot ℝ} (hf : RWbMeas G F) :
    RelMeas G (fun x => F x ≠ ⊥) :=
  (relMeas_of_set G hf.bot_meas).not.congr (fun x hx => by
    simp [hf.bot_iff x hx])

lemma iteRelW {P : X → Prop} {F H : X → WithBot ℝ} (hP : RelMeas G P)
    (hF : RWbMeas G F) (hH : RWbMeas G H) :
    Nonempty (RWbMeas G (fun x => if P x then F x else H x)) := by
  obtain ⟨T, hTm, hT⟩ := hP
  refine ⟨
    { botS := (T ∩ hF.botS) ∪ (Tᶜ ∩ hH.botS)
      valR := fun x => if x ∈ T then hF.valR x else hH.valR x
      bot_meas := (hTm.inter hF.bot_meas).union (hTm.compl.inter hH.bot_meas)
      val_meas := Measurable.ite hTm hF.val_meas hH.val_meas
      bot_iff := ?_
      val_eq := ?_ }⟩
  · intro x hx
    by_cases hp : P x
    · have hxt : x ∈ T := (hT x hx).mp hp
      simp only [hp, reduceIte, hxt, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        true_and, not_true, false_and, or_false]
      exact hF.bot_iff x hx
    · have hxt : x ∉ T := fun h => hp ((hT x hx).mpr h)
      simp only [hp, reduceIte, hxt, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        not_false_eq_true, true_and, false_and, false_or, false_or]
      exact hH.bot_iff x hx
  · intro x hx
    by_cases hp : P x
    · have hxt : x ∈ T := (hT x hx).mp hp
      simp [hp, hxt, hF.val_eq x hx]
    · have hxt : x ∉ T := fun h => hp ((hT x hx).mpr h)
      simp [hp, hxt, hH.val_eq x hx]

lemma labValTrueRel {Xf Jf : X → WithBot ℝ} (hx : RWbMeas G Xf) (hj : RWbMeas G Jf)
    (bp : ℝ) : RelMeas G (fun x => labVal (Xf x) (Jf x) bp = some true) := by
  have hm := maxW hx (addW hj (constW bp))
  have hne := neBotRel hm
  have hlt := ltRel hx (addW hj (constW bp))
  apply (hne.and hlt.not).congr
  intro x _
  exact (BelowMeas.labVal_true_iff _ _ _).symm

lemma labValFalseRel {Xf Jf : X → WithBot ℝ} (hx : RWbMeas G Xf) (hj : RWbMeas G Jf)
    (bp : ℝ) : RelMeas G (fun x => labVal (Xf x) (Jf x) bp = some false) := by
  have hm := maxW hx (addW hj (constW bp))
  have hne := neBotRel hm
  have hlt := ltRel hx (addW hj (constW bp))
  apply (hne.and hlt).congr
  intro x _
  exact (labVal_false_iff (x := Xf x) (j := Jf x) (bp := bp)).symm

/-- Explicit enumeration of `WithBot ℤ` used to cover `G` by level pieces. -/
def eWB (n : ℕ) : WithBot ℤ :=
  if n = 0 then ⊥
  else if n % 2 = 1 then (((n - 1) / 2 : ℕ) : ℤ)
  else (-(((n - 2) / 2 : ℕ) : ℤ) - 1 : ℤ)

lemma eWB_surj (v : WithBot ℤ) : ∃ n : ℕ, eWB n = v := by
  cases v with
  | bot => exact ⟨0, by simp [eWB]⟩
  | coe m =>
    by_cases hm : 0 ≤ m
    · refine ⟨2 * m.toNat + 1, ?_⟩
      have h1 : 2 * m.toNat + 1 ≠ 0 := by omega
      have h2 : (2 * m.toNat + 1) % 2 = 1 := by omega
      have h3 : (2 * m.toNat + 1 - 1) / 2 = m.toNat := by omega
      have hmz : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
      simp only [eWB, ite_eq_right h1, ite_eq_left h2, h3]
      rw [hmz]
    · refine ⟨2 * (-m - 1).toNat + 2, ?_⟩
      have h1 : 2 * (-m - 1).toNat + 2 ≠ 0 := by omega
      have h2 : ¬ (2 * (-m - 1).toNat + 2) % 2 = 1 := by omega
      have h3 : (2 * (-m - 1).toNat + 2 - 2) / 2 = (-m - 1).toNat := by omega
      have hm2 : (-m - 1).toNat = -m - 1 := Int.toNat_of_nonneg (by omega)
      have heqZ : (-(((2 * (-m - 1).toNat + 2 - 2) / 2 : ℕ) : ℤ) - 1 : ℤ) = m := by
        rw [h3, hm2]
        omega
      simp only [eWB, ite_eq_right h1, ite_eq_right h2]
      rw [heqZ]

lemma rwbOfDisc {f : X → WithBot ℤ} (hf : ∀ v : WithBot ℤ, RelMeas G (fun x => f x = v)) :
    Nonempty (RWbMeas G (fun x => DoubleRing.real (f x))) := by
  classical
  choose T hTm hT using hf
  let Dom : ℕ → Set X := fun n => T (eWB n)
  have hDom : ∀ n, MeasurableSet (Dom n) := fun n => hTm (eWB n)
  have hcov : ∀ x ∈ G, ∃ n, x ∈ Dom n := by
    intro x hx
    obtain ⟨n, hn⟩ := eWB_surj (f x)
    exact ⟨n, (hT (eWB n) x hx).mp (by rw [hn])⟩
  refine ⟨piecesW Dom hDom hcov (fun n => ?_)⟩
  have hconst := wbConstW (G := G ∩ Dom n) (DoubleRing.real (eWB n))
  apply hconst.congr
  intro x hx
  have hfx : f x = eWB n := (hT (eWB n) x hx.1).mpr hx.2
  rw [hfx]

lemma bestRel {f : X → ℤ → WithBot ℤ} (hf : ∀ y v, RelMeas G (fun x => f x y = v))
    (v : WithBot ℤ) :
    RelMeas G (fun x => DoubleRing.best (fun y => f x y) = v) := by
  classical
  have h1 : RelMeas G (fun x => ∃ k : ℤ, ∃ y, f x y = (k : WithBot ℤ)) :=
    relMeas_ex (fun k => relMeas_ex (fun y => hf y (k : WithBot ℤ)))
  have h2 : RelMeas G (fun x =>
      ∃ K : ℤ, ∀ k : ℤ, (∃ y, f x y = (k : WithBot ℤ)) → k ≤ K) :=
    relMeas_ex (fun K => relMeas_all (fun k =>
      (relMeas_ex (fun y => hf y (k : WithBot ℤ))).imp (relMeas_const (k ≤ K))))
  have hC : RelMeas G (fun x =>
      (∃ k : ℤ, ∃ y, f x y = (k : WithBot ℤ)) ∧
        ∃ K : ℤ, ∀ k : ℤ, (∃ y, f x y = (k : WithBot ℤ)) → k ≤ K) := h1.and h2
  have hs : RelMeas G (fun x =>
      ((sSup {k : ℤ | ∃ y, f x y = (k : WithBot ℤ)} : ℤ) : WithBot ℤ) = v) := by
    have hZ (k : ℤ) : RelMeas G (fun x => k ∈ {k : ℤ | ∃ y, f x y = (k : WithBot ℤ)}) :=
      (relMeas_ex (fun y => hf y (k : WithBot ℤ))).congr (fun x _ => Iff.rfl)
    simpa using relMeas_disc (fun m => rel_sup_value hZ m) (fun m => ((m : ℤ) : WithBot ℤ) = v)
  have hR := (hC.and hs).or (hC.not.and (relMeas_const (⊥ = v)))
  apply hR.congr
  intro x _
  unfold DoubleRing.best
  by_cases hpx : (∃ k : ℤ, ∃ y, f x y = (k : WithBot ℤ)) ∧
      ∃ K : ℤ, ∀ k : ℤ, (∃ y, f x y = (k : WithBot ℤ)) → k ≤ K
  · rw [ite_eq_left hpx]
    constructor
    · rintro (⟨_, hsv⟩ | ⟨hn, _⟩)
      · exact hsv
      · exact absurd hpx hn
    · intro hv
      exact Or.inl ⟨hpx, hv⟩
  · rw [ite_eq_right hpx]
    constructor
    · rintro (⟨hp, _⟩ | ⟨_, hbot⟩)
      · exact absurd hp hpx
      · exact hbot
    · intro hv
      exact Or.inr ⟨hpx, hv⟩

def mono {G H : Set X} {F : X → WithBot ℝ} (hHG : H ⊆ G) (hf : RWbMeas G F) :
    RWbMeas H F where
  botS := hf.botS
  valR := hf.valR
  bot_meas := hf.bot_meas
  val_meas := hf.val_meas
  bot_iff := fun x hx => hf.bot_iff x (hHG hx)
  val_eq := fun x hx => hf.val_eq x (hHG hx)

end RWbMeas

lemma gSup_eq_finset_sup {F H : ℤ → WithBot ℝ} (BX : Finset ℤ)
    (hsub : ∀ y, F y ≠ ⊥ → y ∈ BX) :
    gSup F H = BX.sup (fun y => F y + H y) := by
  classical
  have hFsub : {z : ℤ | F z ≠ ⊥} ⊆ (BX : Set ℤ) := fun z hz => hsub z hz
  have hFfin : {z : ℤ | F z ≠ ⊥}.Finite := BX.finite_toSet.subset hFsub
  have hfin : (Set.range (fun y => F y + H y)).Finite := range_add_left_finite H hFfin
  unfold gSup
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro z ⟨y, rfl⟩
    by_cases hy : y ∈ BX
    · exact Finset.le_sup (f := fun y => F y + H y) hy
    · have hFb : F y = ⊥ := by
        by_contra hne
        exact hy (hsub y hne)
      simp [hFb]
  · apply Finset.sup_le
    intro y _
    exact le_csSup hfin.bddAbove (Set.mem_range_self y)

def gSupRW {X : Type*} [MeasurableSpace X] {G : Set X}
    {F H : X → ℤ → WithBot ℝ}
    (hF : ∀ y, RWbMeas G (fun x => F x y)) (hH : ∀ y, RWbMeas G (fun x => H x y))
    (hsub : ∀ x ∈ G, ∃ S : Finset ℤ, ∀ y, F x y ≠ ⊥ → y ∈ S) :
    RWbMeas G (fun x => gSup (F x) (H x)) := by
  classical
  have eFin_surj : ∀ S : Finset ℤ, ∃ n : ℕ, (Encodable.decode (α := Finset ℤ) n).getD ∅ = S := by
    intro S
    refine ⟨Encodable.encode S, ?_⟩
    simp [Encodable.encodek]
  let eFin : ℕ → Finset ℤ := fun n => (Encodable.decode (α := Finset ℤ) n).getD ∅
  let Dom : ℕ → Set X := fun n => ⋂ y : ℤ, (hF y).botS ∪ {x : X | y ∈ eFin n}
  have hsetm (n : ℕ) (y : ℤ) : MeasurableSet {x : X | y ∈ eFin n} := by
    by_cases hy : y ∈ eFin n
    · rw [show {x : X | y ∈ eFin n} = Set.univ by ext x; simp [hy]]
      exact MeasurableSet.univ
    · rw [show {x : X | y ∈ eFin n} = (∅ : Set X) by ext x; simp [hy]]
      exact MeasurableSet.empty
  have hDom : ∀ n, MeasurableSet (Dom n) := by
    intro n
    exact MeasurableSet.iInter (fun y => (hF y).bot_meas.union (hsetm n y))
  have hcov : ∀ x ∈ G, ∃ n, x ∈ Dom n := by
    intro x hx
    obtain ⟨S, hS⟩ := hsub x hx
    obtain ⟨n, hn⟩ := eFin_surj S
    refine ⟨n, Set.mem_iInter.mpr fun y => ?_⟩
    by_cases hy : y ∈ eFin n
    · right
      simpa using hy
    · left
      have hSn : eFin n = S := hn
      have hyS : y ∉ S := fun h => hy (by rw [hSn]; exact h)
      apply (hF y).bot_iff x hx |>.mp
      by_contra hne
      exact hyS (hS y hne)
  apply RWbMeas.piecesW Dom hDom hcov
  intro n
  have hFn : ∀ y, RWbMeas (G ∩ Dom n) (fun x => F x y) :=
    fun y => (hF y).mono Set.inter_subset_left
  have hHn : ∀ y, RWbMeas (G ∩ Dom n) (fun x => H x y) :=
    fun y => (hH y).mono Set.inter_subset_left
  have hfin := RWbMeas.finSupW (G := G ∩ Dom n) (eFin n)
    (fun y => RWbMeas.addW (hFn y) (hHn y))
  have fw := hfin.some
  apply fw.congr
  intro x hx
  have hbox : ∀ y, F x y ≠ ⊥ → y ∈ eFin n := by
    intro y hy
    have hmem := Set.mem_iInter.mp hx.2 y
    rcases hmem with hbot | hyE
    · exact absurd hbot (mt ((hF y).bot_iff x hx.1).mpr hy)
    · exact hyE
  exact (gSup_eq_finset_sup (eFin n) hbox).symm

end TetrominoDeposition.Exchange.PriceIdentity
