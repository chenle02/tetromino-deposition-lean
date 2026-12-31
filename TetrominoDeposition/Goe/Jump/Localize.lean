/-
Le Chen. Locality of a random kernel, for a random input with the law of the motion and with
arbitrary extra data: an output interval can be computed on an enlarged window, and two
separated output intervals from two independent kernels. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.TotalVar
public import TetrominoDeposition.Goe.Jump.Mean
import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace TetrominoDeposition.Goe.Jump

/-- Profiles and kernels on the rational sites. -/
abbrev Path := ℚ → ℝ
abbrev Ker := ℚ → ℚ → ℝ

/-- The rational sites of a real set. -/
def rats (J : Set ℝ) : Set ℚ := {q | (q : ℝ) ∈ J}

/-- The output of the kernel k from the profile G on the window W, pinned at the site b. It moves
with G under every shift by a constant. -/
def act (W : Set ℚ) (b : ℚ) (k : Ker) (G : Path) : Path := fun y =>
  G b + ⨆ q : W, (G q - G b + k q y)

lemma act_shift (W : Set ℚ) (b : ℚ) (k : Ker) (G : Path) (c : ℝ) :
    act W b k (fun q => G q + c) = fun y => act W b k G y + c := by
  ext y
  simp only [act, add_sub_add_right_eq_sub]
  ring

lemma act_meas (W : Set ℚ) (b : ℚ) : Measurable fun p : Ker × Path => act W b p.1 p.2 := by
  refine measurable_pi_iff.2 fun y => ?_
  have g (q : ℚ) : Measurable fun p : Ker × Path => p.2 q :=
    (measurable_pi_apply q).comp measurable_snd
  have h (q : ℚ) : Measurable fun p : Ker × Path => p.1 q y :=
    (measurable_pi_apply y).comp ((measurable_pi_apply q).comp measurable_fst)
  exact (g b).add (.iSup fun q => ((g q).sub (g b)).add (h q))

lemma act_comp {α : Type*} [MeasurableSpace α] {f : α → Ker} {g : α → Path} (hf : Measurable f)
    (hg : Measurable g) (W : Set ℚ) (b : ℚ) : Measurable fun a => act W b (f a) (g a) :=
  (act_meas W b).comp (hf.prodMk hg)

lemma act_congr {W : Set ℚ} {b : ℚ} (hb : b ∈ W) (k : Ker) {G G' : Path}
    (h : ∀ q ∈ W, G q = G' q) : act W b k G = act W b k G' := by
  ext y
  simp only [act, h b hb]
  congr 1
  exact iSup_congr fun q => by rw [h q q.2]

/-- A profile kept on the sites J. -/
def clip (J : Set ℚ) (f : Path) : Path := J.indicator f

lemma clip_meas (J : Set ℚ) : Measurable (clip J) := by
  classical
  refine measurable_pi_iff.2 fun q => ?_
  by_cases h : q ∈ J
  · simpa [clip, h] using measurable_pi_apply q
  · simp [clip, h]

lemma clip_eq {J : Set ℚ} {f g : Path} (h : ∀ q ∈ J, f q = g q) : clip J f = clip J g := by
  ext q
  by_cases hq : q ∈ J
  · simp [clip, hq, h q hq]
  · simp [clip, hq]

/-- The rational values of a real path and of a real kernel. -/
def pathQ (f : ℝ → ℝ) : Path := fun q => f q
def kerQ (k : ℝ → ℝ → ℝ) : Ker := fun x y => k x y

lemma pathQ_meas : Measurable pathQ := measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma kerQ_meas : Measurable kerQ := measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y =>
  (measurable_pi_apply (y : ℝ)).comp (measurable_pi_apply (x : ℝ))

/-- Where the maxima are finite the pinned output is the output. -/
lemma act_eq {W : Set ℝ} {b : ℚ} (hb : (b : ℝ) ∈ W) {k : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {y : ℚ}
    (bd : BddAbove (range fun x : {q : ℚ // (q : ℝ) ∈ W} => G x.1 + k x.1 y)) :
    act (rats W) b (kerQ k) (pathQ G) y = ratOutput k W G y := by
  have := rat_add (H' := fun x => G x - G b) (c := -G b) ⟨⟨b, hb⟩⟩ bd
    fun x _ => sub_eq_add_neg _ _
  have e : act (rats W) b (kerQ k) (pathQ G) y =
      G b + ratOutput k W (fun x => G x - G b) y := rfl
  rw [e, this]
  ring

/-- **Locality.** Up to m output intervals of length at most l with gaps larger than 2 ρ. One
kernel has a coupling with independent copies such that its outputs on the intervals are those of
the copies on the windows enlarged by ρ, off probability ε. -/
def Spread (κ : Measure Ker) (β : Measure Path) (m : ℕ) (ρ l ε : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ) (c : Fin n → ℚ), n ≤ m → (∀ i, a i ≤ b i ∧ b i - a i ≤ l) →
    (∀ i j, i < j → b i + ρ < a j - ρ) → (∀ i, (c i : ℝ) ∈ Icc (a i - ρ) (b i + ρ)) →
    ∃ γ : Measure (Ker × (Fin n → Ker)), IsProbabilityMeasure γ ∧ γ.map Prod.fst = κ ∧
      γ.map Prod.snd = Measure.pi (fun _ => κ) ∧
      (γ.prod β) {z | ∃ i, ∃ q ∈ rats (Icc (a i) (b i)), act univ 0 z.1.1 z.2 q ≠
        act (rats (Icc (a i - ρ) (b i + ρ))) (c i) (z.1.2 i) z.2 q} ≤ ENNReal.ofReal ε

section Make

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- The law of the kernel of duration t^120 and of the path, on the rational sites. -/
def kerLaw (P : Measure Ω) (K : ℝ → Ω → ℝ → ℝ → ℝ) (t : ℝ) : Measure Ker :=
  P.map fun ω => kerQ (K (t ^ 120) ω)

def pathLaw (Q : Measure S) (B : S → ℝ → ℝ) : Measure Path := Q.map fun σ => pathQ (B σ)

omit [IsProbabilityMeasure P] in
/-- The coupling of the hypothesis gives locality on the rational sites. -/
theorem spread_of (hB : TwoSidedMotion Q B) {m : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (la : LocalAgreement P K Q B m A) (bdd : ∀ t ∈ Small, ∀ y : ℝ, ∀ᵐ p : Ω × S ∂P.prod Q,
      BddAbove (range fun x => B p.2 x + K (t ^ 120) p.1 x y)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t M : ℝ, t ∈ Small → 1 ≤ M →
      Spread (kerLaw P K t) (pathLaw Q B) m (half t) (M * t ^ 80) (bad C c M t) := by
  obtain ⟨C, c, hC, hc, H⟩ := exists_coupled hB.continuous la
  refine ⟨C, c, hC, hc, fun t M ht hM n a b s hn hab hd hs => ?_⟩
  have e := scale_rpow ht.1 80 (2 / 3) (by norm_num)
  have h0 := half_pos ht
  have R1 : 1 ≤ 1 / 4 * t⁻¹ ^ 4 := by
    have h1 := four_small ht
    have h2 : 0 < t ^ 4 := pow_pos ht.1 _
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ h2]
    linarith
  have := H (t ^ 120) 0 M (1 / 4 * t⁻¹ ^ 4) (pow_pos ht.1 _) (pow_le_one₀ ht.1.le (small_le ht))
    (by simpa using hA) hM R1 n a b hn (by simpa only [e] using hab)
  rw [e, ratio_eq ht] at this
  obtain ⟨T, mT, U, pU, k, copy, N, cp, hN⟩ := this fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.disjoint_left.2 fun x hx hy => absurd (hx.2.trans_lt (hd i j h)) (not_lt.2 hy.1)
    · exact Set.disjoint_left.2 fun x hx hy => absurd (hy.2.trans_lt (hd j i h)) (not_lt.2 hx.1)
  let J : T → Ker × (Fin n → Ker) := fun τ => (kerQ (k τ), fun i => kerQ (copy i τ))
  have aJ : AEMeasurable J U := (kerQ_meas.comp_aemeasurable cp.law.aemeasurable_fst).prodMk
    (aemeasurable_pi_iff.2 fun i => kerQ_meas.comp_aemeasurable (cp.copyLaw i).aemeasurable_fst)
  have law {k' : T → ℝ → ℝ → ℝ} (l : IdentDistrib k' (K (t ^ 120)) U P) :
      U.map (fun τ => kerQ (k' τ)) = kerLaw P K t := (l.comp kerQ_meas).map_eq
  have mB : Measurable fun σ => pathQ (B σ) := pathQ_meas.comp hB.measurable
  refine ⟨U.map J, Measure.isProbabilityMeasure_map_iff aJ |>.2 pU, ?_, ?_, ?_⟩
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable aJ]
    exact law cp.law
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable aJ]
    have ind : iIndepFun (fun i τ => kerQ (copy i τ)) U := cp.indep.comp _ fun _ => kerQ_meas
    have := (iIndepFun_iff_map_fun_eq_pi_map fun i =>
      kerQ_meas.comp_aemeasurable (cp.copyLaw i).aemeasurable_fst).1 ind
    refine this.trans ?_
    congr 1
    ext1 i
    exact law (cp.copyLaw i)
  set D : Set ((Ker × (Fin n → Ker)) × Path) := {z | ∃ i, ∃ q ∈ rats (Icc (a i) (b i)),
    act univ 0 z.1.1 z.2 q ≠ act (rats (Icc (a i - half t) (b i + half t))) (s i) (z.1.2 i) z.2 q}
  have mD : MeasurableSet D := by
    have e : D = ⋃ i, ⋃ q ∈ rats (Icc (a i) (b i)), {z | act univ 0 z.1.1 z.2 q ≠
        act (rats (Icc (a i - half t) (b i + half t))) (s i) (z.1.2 i) z.2 q} := by
      ext z; simp [D]
    rw [e]
    refine .iUnion fun i => .biUnion (to_countable _) fun q _ => ?_
    refine (measurableSet_eq_fun ?_ ?_).compl
    · exact (measurable_pi_apply q).comp (act_comp (measurable_fst.comp measurable_fst)
        measurable_snd univ 0)
    · have h : Measurable fun z : (Ker × (Fin n → Ker)) × Path => z.1.2 i :=
        (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
      exact (measurable_pi_apply q).comp (act_comp h measurable_snd _ (s i))
  have pr : (U.map J).prod (pathLaw Q B) = (U.prod Q).map fun z => (J z.1, pathQ (B z.2)) := by
    have : SFinite Q := inferInstance
    rw [pathLaw]
    exact Measure.map_prod_map_of_aemeasurable U Q aJ mB.aemeasurable
  have aP : AEMeasurable (fun z : T × S => (J z.1, pathQ (B z.2))) (U.prod Q) :=
    aJ.comp_fst.prodMk (mB.aemeasurable.comp_snd)
  rw [pr, Measure.map_apply_of_aemeasurable aP mD]
  -- finite maxima for the kernel on T
  have fin : ∀ᵐ p : T × S ∂U.prod Q, ∀ q : ℚ,
      BddAbove (range fun x : {r : ℚ // (r : ℝ) ∈ univ} => B p.2 x.1 + k p.1 x.1 q) := by
    rw [ae_all_iff]
    intro q
    let Z : Set (Ker × Path) := {z | BddAbove (range fun x : ℚ => z.2 x + z.1 x q)}
    have mZ : MeasurableSet Z := by
      refine measurableSet_bddAbove_range fun x => ?_
      exact ((measurable_pi_apply x).comp measurable_snd).add
        ((measurable_pi_apply q).comp ((measurable_pi_apply x).comp measurable_fst))
    have full : ∀ᵐ z ∂(kerLaw P K t).prod (pathLaw Q B), z ∈ Z := by
      have mK : AEMeasurable (fun ω => kerQ (K (t ^ 120) ω)) P :=
        kerQ_meas.comp_aemeasurable cp.law.aemeasurable_snd
      have e : (kerLaw P K t).prod (pathLaw Q B) =
          (P.prod Q).map fun z => (kerQ (K (t ^ 120) z.1), pathQ (B z.2)) :=
        Measure.map_prod_map_of_aemeasurable P Q mK mB.aemeasurable
      rw [e]
      refine (ae_map_iff (p := (· ∈ Z)) (mK.comp_fst.prodMk mB.aemeasurable.comp_snd) mZ).2 ?_
      filter_upwards [bdd t ht q] with p hp
      refine hp.mono ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    have e : (kerLaw P K t).prod (pathLaw Q B) =
        (U.prod Q).map fun z => (kerQ (k z.1), pathQ (B z.2)) := by
      rw [← law cp.law]
      exact Measure.map_prod_map_of_aemeasurable U Q
        (kerQ_meas.comp_aemeasurable cp.law.aemeasurable_fst) mB.aemeasurable
    rw [e] at full
    have full' := (ae_map_iff (p := (· ∈ Z)) ((kerQ_meas.comp_aemeasurable
      cp.law.aemeasurable_fst).comp_fst.prodMk mB.aemeasurable.comp_snd) mZ).1 full
    filter_upwards [full'] with p hp
    refine BddAbove.mono ?_ (show BddAbove _ from hp)
    rintro _ ⟨x, rfl⟩
    exact ⟨x.1, rfl⟩
  refine le_trans (measure_mono_ae ?_) hN
  filter_upwards [fin] with p hp hD
  by_contra hn
  obtain ⟨i, q, hq, ne⟩ := hD
  refine ne ?_
  have a1 := act_eq (b := 0) (mem_univ _) (hp q)
  have a2 := act_eq (hs i) (window_bdd (cp.copyCont i p.1) (hB.continuous p.2)
    (a i - half t) (b i + half t) q)
  have a3 := cp.agree p hn i q hq
  simp only [tilt_zero] at a3
  exact a1.trans (a3.trans a2.symm)

end Make

section Use

variable {κ : Measure Ker} {β : Measure Path} [IsProbabilityMeasure κ] {m : ℕ} {ρ l ε : ℝ}
  {Ξ : Type*} [MeasurableSpace Ξ] {ξ : Measure Ξ} [IsProbabilityMeasure ξ] {Y : Ξ → Path}

/-- One output interval can be computed on the enlarged window. -/
theorem Spread.window (sp : Spread κ β m ρ l ε) (hm : 1 ≤ m) (hε : 0 ≤ ε) (mY : Measurable Y)
    (law : ξ.map Y = β) {a b : ℝ} {c : ℚ} (hab : a ≤ b) (hl : b - a ≤ l)
    (hc : (c : ℝ) ∈ Icc (a - ρ) (b + ρ)) :
    TV ε ((κ.prod ξ).map fun z => (z.2, clip (rats (Icc a b)) (act univ 0 z.1 (Y z.2))))
      ((κ.prod ξ).map fun z => (z.2, clip (rats (Icc a b))
        (act (rats (Icc (a - ρ) (b + ρ))) c z.1 (Y z.2)))) := by
  obtain ⟨γ, pγ, l1, l2, small⟩ := sp 1 (fun _ => a) (fun _ => b) (fun _ => c) hm
    (fun _ => ⟨hab, hl⟩) (fun i j h => absurd h (by omega)) fun _ => hc
  have l3 : γ.map (fun z => z.2 0) = κ := by
    have := (measurePreserving_eval (fun _ : Fin 1 => κ) 0).map_eq
    rw [← l2, Measure.map_map (measurable_pi_apply 0) measurable_snd] at this
    exact this
  have m2 : Measurable fun z : Ker × (Fin 1 → Ker) => z.2 0 :=
    (measurable_pi_apply 0).comp measurable_snd
  have push {f : Ker × (Fin 1 → Ker) → Ker} (mf : Measurable f) (h : γ.map f = κ) {X : Type _}
      [MeasurableSpace X] {g : Ker × Ξ → X} (mg : Measurable g) :
      (κ.prod ξ).map g = (γ.prod ξ).map fun z => g (f z.1, z.2) := by
    have e := Measure.map_prod_map γ ξ mf measurable_id
    rw [h, Measure.map_id] at e
    rw [e, Measure.map_map mg (mf.prodMap measurable_id)]
    rfl
  have mo (W : Set ℚ) (c : ℚ) : Measurable fun z : Ker × Ξ =>
      (z.2, clip (rats (Icc a b)) (act W c z.1 (Y z.2))) :=
    measurable_snd.prodMk ((clip_meas _).comp ((act_meas W c).comp
      (measurable_fst.prodMk (mY.comp measurable_snd))))
  rw [push measurable_fst l1 (mo _ _), push m2 l3 (mo _ _)]
  have pr : (γ.prod ξ).map (fun z => (z.1, Y z.2)) = γ.prod β := by
    have e := Measure.map_prod_map γ ξ measurable_id mY
    rw [law, Measure.map_id] at e
    exact e.symm
  rw [← pr] at small
  refine TV.of_agree hε ((mo _ _).comp ((measurable_fst.comp measurable_fst).prodMk
    measurable_snd)).aemeasurable ((mo _ _).comp ((m2.comp measurable_fst).prodMk
    measurable_snd)).aemeasurable ((Measure.le_map_apply (measurable_fst.prodMk
      (mY.comp measurable_snd)).aemeasurable _).trans small) fun z hz => ?_
  refine Prod.ext rfl (clip_eq fun q hq => ?_)
  by_contra ne
  exact hz ⟨0, q, hq, ne⟩

/-- Two separated output intervals can be computed on windows from independent kernels. -/
theorem Spread.split (sp : Spread κ β m ρ l ε) (hm : 2 ≤ m) (hε : 0 ≤ ε) (mY : Measurable Y)
    (law : ξ.map Y = β) {a b a' b' : ℝ} {c c' : ℚ} (hab : a ≤ b) (hl : b - a ≤ l)
    (hab' : a' ≤ b') (hl' : b' - a' ≤ l) (gap : b + ρ < a' - ρ)
    (hc : (c : ℝ) ∈ Icc (a - ρ) (b + ρ)) (hc' : (c' : ℝ) ∈ Icc (a' - ρ) (b' + ρ)) :
    TV ε ((κ.prod ξ).map fun z => (z.2, clip (rats (Icc a b)) (act univ 0 z.1 (Y z.2)),
        clip (rats (Icc a' b')) (act univ 0 z.1 (Y z.2))))
      (((κ.prod κ).prod ξ).map fun z => (z.2,
        clip (rats (Icc a b)) (act (rats (Icc (a - ρ) (b + ρ))) c z.1.1 (Y z.2)),
        clip (rats (Icc a' b')) (act (rats (Icc (a' - ρ) (b' + ρ))) c' z.1.2 (Y z.2)))) := by
  obtain ⟨γ, pγ, l1, l2, small⟩ := sp 2 ![a, a'] ![b, b'] ![c, c'] hm
    (fun i => by fin_cases i <;> [exact ⟨hab, hl⟩; exact ⟨hab', hl'⟩])
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact gap)
    fun i => by fin_cases i <;> [exact hc; exact hc']
  have m2 : Measurable fun z : Ker × (Fin 2 → Ker) => (z.2 0, z.2 1) :=
    ((measurable_pi_apply 0).comp measurable_snd).prodMk
      ((measurable_pi_apply 1).comp measurable_snd)
  have l3 : γ.map (fun z => (z.2 0, z.2 1)) = κ.prod κ := by
    have := (measurePreserving_finTwoArrow κ).map_eq
    rw [← l2, Measure.map_map (MeasurableEquiv.measurable _) measurable_snd] at this
    exact this
  have push {Z : Type _} [MeasurableSpace Z] {κ' : Measure Z} {f : Ker × (Fin 2 → Ker) → Z}
      (mf : Measurable f) (h : γ.map f = κ') {X : Type _}
      [MeasurableSpace X] {g : Z × Ξ → X} (mg : Measurable g) :
      (κ'.prod ξ).map g = (γ.prod ξ).map fun z => g (f z.1, z.2) := by
    have e := Measure.map_prod_map γ ξ mf measurable_id
    rw [h, Measure.map_id] at e
    rw [e, Measure.map_map mg (mf.prodMap measurable_id)]
    rfl
  have one {Z : Type _} [MeasurableSpace Z] {f : Z → Ker} (mf : Measurable f) (J W : Set ℚ)
      (c : ℚ) : Measurable fun z : Z × Ξ => clip J (act W c (f z.1) (Y z.2)) :=
    (clip_meas J).comp ((act_meas W c).comp
      ((mf.comp measurable_fst).prodMk (mY.comp measurable_snd)))
  have g1 : Measurable fun z : Ker × Ξ => (z.2, clip (rats (Icc a b)) (act univ 0 z.1 (Y z.2)),
      clip (rats (Icc a' b')) (act univ 0 z.1 (Y z.2))) :=
    measurable_snd.prodMk ((one measurable_id _ _ _).prodMk (one measurable_id _ _ _))
  have g2 : Measurable fun z : (Ker × Ker) × Ξ => (z.2,
        clip (rats (Icc a b)) (act (rats (Icc (a - ρ) (b + ρ))) c z.1.1 (Y z.2)),
        clip (rats (Icc a' b')) (act (rats (Icc (a' - ρ) (b' + ρ))) c' z.1.2 (Y z.2))) :=
    measurable_snd.prodMk ((one measurable_fst _ _ _).prodMk (one measurable_snd _ _ _))
  rw [push measurable_fst l1 g1, push m2 l3 g2]
  have pr : (γ.prod ξ).map (fun z => (z.1, Y z.2)) = γ.prod β := by
    have e := Measure.map_prod_map γ ξ measurable_id mY
    rw [law, Measure.map_id] at e
    exact e.symm
  rw [← pr] at small
  refine TV.of_agree hε (g1.comp ((measurable_fst.comp measurable_fst).prodMk
    measurable_snd)).aemeasurable (g2.comp ((m2.comp measurable_fst).prodMk
    measurable_snd)).aemeasurable ((Measure.le_map_apply (measurable_fst.prodMk
      (mY.comp measurable_snd)).aemeasurable _).trans small) fun z hz => ?_
  refine Prod.ext rfl (Prod.ext (clip_eq fun q hq => ?_) (clip_eq fun q hq => ?_))
  · by_contra ne
    exact hz ⟨0, q, hq, ne⟩
  · by_contra ne
    exact hz ⟨1, q, hq, ne⟩

end Use

end TetrominoDeposition.Goe.Jump
