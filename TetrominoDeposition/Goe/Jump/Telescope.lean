/-
Le Chen. The event on which all profiles are close to the input, the second differences on one
cell in the two worlds, and the sum over the cells. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Compare

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Goe.Jump

set_option linter.unusedSectionVars false

/-- The sites of the box. -/
abbrev box (M : ℝ) : Set ℚ := rats (Icc (-(3 * M)) (3 * M))

/-- The input oscillates by at most Δ/2 on lengths 10 w. -/
def Steady (w : ℚ) (M Δ : ℝ) (G : Path) : Prop :=
  ∀ q ∈ box M, ∀ r ∈ box M, |(q : ℝ) - r| ≤ 10 * w → |G q - G r| ≤ Δ / 2

/-- Two profiles within Δ/2 on the outer sites. -/
def Close (M Δ : ℝ) (A G : Path) : Prop := ∀ q ∈ outer M, |A q - G q| ≤ Δ / 2

lemma close_meas {α : Type*} [MeasurableSpace α] {f g : α → Path} (hf : Measurable f)
    (hg : Measurable g) (M Δ : ℝ) : MeasurableSet {a | Close M Δ (f a) (g a)} := by
  have : {a | Close M Δ (f a) (g a)} = ⋂ q ∈ outer M, {a | |f a q - g a q| ≤ Δ / 2} := by
    ext a; simp [Close]
  rw [this]
  refine .biInter (to_countable _) fun q _ => measurableSet_le ?_ measurable_const
  have h : Measurable fun a => f a q - g a q :=
    ((measurable_pi_apply q).comp hf).sub ((measurable_pi_apply q).comp hg)
  exact measurable_norm.comp h

/-- The bounds for the exceptional events. -/
structure Calm (κ₁ κ' : Measure Ker) (β : Measure Path) (w : ℚ) (M Δ η : ℝ) : Prop where
  osc : β {G | ¬ Steady w M Δ G} ≤ ENNReal.ofReal η
  bdd : ∀ᵐ G ∂β, ∃ c, ∀ q ∈ box M, |G q| ≤ c
  near₁ : (κ₁.prod β) {z | ¬ Close M Δ (out z.1 z.2) z.2} ≤ ENNReal.ofReal η
  near' : (κ'.prod β) {z | ¬ Close M Δ (out z.1 z.2) z.2} ≤ ENNReal.ofReal η

section Sums

variable {κ₁ κ₂ κ' : Measure Ker} {β : Measure Path} [IsProbabilityMeasure κ₁]
  [IsProbabilityMeasure κ₂] [IsProbabilityMeasure κ'] [IsProbabilityMeasure β]
  {w z₀ : ℚ} {M ρ l m₀ ε Δ η : ℝ} {n : ℕ} {ψ : ℝ → ℝ} {m : ℕ} {φ : (Fin m → ℝ) → ℝ} {C : ℝ}

/-- The reverse profile is close to its output. -/
lemma Calm.back_near (cm : Calm κ₁ κ' β w M Δ η) (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) :
    (κ'.prod β) {z | ¬ Close M Δ (back z.1 z.2) z.2} ≤ ENNReal.ofReal η := by
  have mp : MeasurePreserving (fun z : Ker × Path => (z.1, (fun q => -z.2 q : Path)))
      (κ'.prod β) (κ'.prod β) :=
    (MeasurePreserving.id κ').prod ⟨neg_meas, kit.sign⟩
  have mS : MeasurableSet {z : Ker × Path | ¬ Close M Δ (out z.1 z.2) z.2} :=
    (close_meas (by fun_prop) measurable_snd M Δ).compl
  refine le_trans (le_of_eq ?_) cm.near'
  rw [← mp.measure_preimage mS.nullMeasurableSet]
  congr 1
  ext z
  refine not_congr (forall₂_congr fun q _ => ?_)
  rw [← abs_neg]
  have : -(back z.1 z.2 q - z.2 q) = out z.1 (fun r => -z.2 r) q - -z.2 q := by
    simp only [back, backW, out]; ring
  rw [this]

lemma back_meas_set (M Δ : ℝ) :
    MeasurableSet {z : Ker × Path | ¬ Close M Δ (back z.1 z.2) z.2} :=
  (close_meas (by fun_prop) measurable_snd M Δ).compl

/-- The output of the second kernel is close to the input. -/
lemma Calm.near₂ (cm : Calm κ₁ κ' β w M Δ η) (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) :
    (κ₂.prod β) {z | ¬ Close M Δ (out z.1 z.2) z.2} ≤ ENNReal.ofReal η := by
  have mS : MeasurableSet {z : Path × Path | ¬ Close M Δ z.2 z.1} :=
    (close_meas measurable_snd measurable_fst M Δ).compl
  have mb : Measurable fun z : Ker × Path => back z.1 z.2 := by fun_prop
  have mp' : Measurable fun z : Ker × Path =>
      (pin 0 (back z.1 z.2), (fun q => z.2 q - back z.1 z.2 0 : Path)) :=
    (pin_comp mb 0).prodMk (drop_comp measurable_snd ((measurable_pi_apply 0).comp mb))
  have h := DFunLike.congr_fun kit.pair {z : Path × Path | ¬ Close M Δ z.2 z.1}
  rw [Measure.map_apply (by fun_prop) mS, Measure.map_apply mp' mS] at h
  refine (le_of_eq h).trans ((le_of_eq ?_).trans (cm.back_near kit))
  congr 1
  ext z
  refine not_congr (forall₂_congr fun q _ => ?_)
  rw [← abs_neg]
  simp only [pin]
  rw [show -(z.2 q - back z.1 z.2 0 - (back z.1 z.2 q - back z.1 z.2 0)) =
    back z.1 z.2 q - z.2 q by ring]

/-- The reverse profile of the output of the first kernel is close to that output. -/
lemma Calm.back_out (cm : Calm κ₁ κ' β w M Δ η) (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) :
    (κ'.prod (κ₁.prod β)) {p | ¬ Close M Δ (back p.1 (out p.2.1 p.2.2)) (out p.2.1 p.2.2)} ≤
      ENNReal.ofReal η := by
  have mp : MeasurePreserving (fun p : Ker × Ker × Path => (p.1, pin 0 (out p.2.1 p.2.2)))
      (κ'.prod (κ₁.prod β)) (κ'.prod β) :=
    (MeasurePreserving.id κ').prod (g := fun z : Ker × Path => pin 0 (out z.1 z.2))
      ⟨by fun_prop, kit.still₁⟩
  refine (le_of_eq ?_).trans (cm.back_near kit)
  rw [← mp.measure_preimage (back_meas_set M Δ).nullMeasurableSet]
  congr 1
  ext p
  refine not_congr (forall₂_congr fun q _ => ?_)
  have e := congrFun (backW_shift univ 0 p.1 (out p.2.1 p.2.2) (out p.2.1 p.2.2 0)) q
  change back p.1 (pin 0 (out p.2.1 p.2.2)) q = back p.1 (out p.2.1 p.2.2) q - _ at e
  dsimp only
  rw [e]
  simp only [pin, sub_sub_sub_cancel_right]

/-- The data of one cell: near maximizers of the two profiles. -/
structure Sites (w : ℚ) (M Δ : ℝ) (U : Path) (V : Fin m → Path) (z x : ℚ) (y : Fin m → ℚ) :
    Prop where
  left : x ∈ inner M ∩ Icc (z - 4 * w) (z + 6 * w) ∧
    ∀ q ∈ inner M ∩ Icc (z - 4 * w) (z + 6 * w), U q ≤ U x + Δ
  right : ∀ i, y i ∈ outer M ∩ Icc (z - 4 * w) (z + 6 * w) ∧
    ∀ q ∈ outer M ∩ Icc (z - 4 * w) (z + 6 * w), V i q ≤ V i (y i) + Δ

/-- One cell for two profiles A₁ and A₂ that replace the output, and B for the reverse input. -/
theorem fills (T : Tests ψ φ C) (fr : Frame w z₀ M ρ l m₀ n) {z : ℚ} {U : Path} {V : Fin m → Path}
    (bU : BddAbove (U '' inner M)) (bV : ∀ i, BddAbove (V i '' outer M)) {x : ℚ} {y : Fin m → ℚ}
    (st : Sites w M Δ U V z x y) (hΔ : 0 ≤ Δ) {G : Path} (bG : ∃ c, ∀ q ∈ box M, |G q| ≤ c)
    (hG : Steady w M Δ G) {X X' Y Y' : Path} (cX : ∀ q ∈ outer M, |X q - G q| ≤ Δ)
    (cX' : ∀ q ∈ outer M, |X' q - G q| ≤ Δ) (cY : ∀ q ∈ outer M, |Y q - G q| ≤ Δ)
    (cY' : ∀ q ∈ outer M, |Y' q - G q| ≤ Δ)
    (oX : ∀ q, q ∉ Icc (z - 4 * w) (z + 6 * w) → X q = X' q)
    (oY : ∀ q, q ∉ Icc (z - 4 * w) (z + 6 * w) → Y q = Y' q) :
    |crossed ψ φ (inner M) (outer M) U V X X' Y Y'| ≤ 4 * C * Δ ^ 2 *
      ∑ i, (both (inner M) (outer M) U (V i) Δ x (y i)).indicator 1 G := by
  have w0 : (0 : ℝ) < w := by exact_mod_cast fr.w0
  have M0 : 0 < M := by linarith [fr.wM]
  have sub : inner M ⊆ outer M := fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have sub' : outer M ⊆ box M := fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain ⟨c, hc⟩ := bG
  refine crossed_cell T ?_ sub hΔ ?_ ?_ cX cX' (fun q hq => cY q (sub hq))
    (fun q hq => cY' q (sub hq)) (fun q _ h => oX q h) (fun q _ h => oY q h) ?_ st.left st.right
  · constructor <;> push_cast <;> linarith
  · obtain ⟨b, hb⟩ := bU
    refine ⟨c + b, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact add_le_add ((le_abs_self _).trans (hc q (sub' (sub hq)))) (hb (mem_image_of_mem _ hq))
  · intro i
    obtain ⟨b, hb⟩ := bV i
    refine ⟨c + b, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact add_le_add ((neg_le_abs _).trans (hc q (sub' hq))) (hb (mem_image_of_mem _ hq))
  · rintro q ⟨hq, q1, q2⟩ r ⟨hr, r1, r2⟩
    have a1 : ((z - 4 * w : ℚ) : ℝ) ≤ q := by exact_mod_cast q1
    have a2 : (q : ℝ) ≤ ((z + 6 * w : ℚ) : ℝ) := by exact_mod_cast q2
    have a3 : ((z - 4 * w : ℚ) : ℝ) ≤ r := by exact_mod_cast r1
    have a4 : (r : ℝ) ≤ ((z + 6 * w : ℚ) : ℝ) := by exact_mod_cast r2
    push_cast at a1 a2 a3 a4
    refine (hG q (sub' hq) r (sub' hr) ?_).trans (by linarith)
    rw [abs_le]
    constructor <;> linarith

/-- A filled gap keeps the profile within Δ of the input. -/
lemma fill_near (w0 : 0 < w) (hΔ : 0 ≤ Δ) {G : Path} (hG : Steady w M Δ G) {g r : ℚ}
    (hg : g ∈ box M) (hr : r ≤ g + 8 * w) (M0 : 0 < M) {A B : Path}
    (hA : ∀ q ∈ outer M, |A q - G q| ≤ Δ) (hB : ∀ q ∈ outer M, |B q - G q| ≤ Δ) :
    ∀ q ∈ outer M, |fill g r A G B q - G q| ≤ Δ := by
  refine fill_close hA hB fun q hq h1 h2 => (hG g hg q
    ⟨by linarith [hq.1], by linarith [hq.2]⟩ ?_).trans (by linarith)
  have a1 : (g : ℝ) < q := by exact_mod_cast h1
  have a2 : (q : ℝ) < ((g + 8 * w : ℚ) : ℝ) := by exact_mod_cast h2.trans_le hr
  have w0' : (0 : ℝ) < w := by exact_mod_cast w0
  push_cast at a2
  rw [abs_le]
  constructor <;> linarith

lemma fill_left {g r q : ℚ} (h : q ≤ g) (A G B : Path) : fill g r A G B q = A q := by
  simp [fill, h]

lemma fill_right {g r q : ℚ} (h : g < q) (h' : r ≤ q) (A G B : Path) : fill g r A G B q = B q := by
  simp [fill, not_le.2 h, not_lt.2 h']

/-- Two fillings with the same profiles agree off a cell that contains both gaps. -/
lemma fill_off {p s g r g' r' q : ℚ} (hq : q ∉ Icc p s) (h1 : p ≤ g) (h2 : r ≤ s) (h3 : g < s)
    (h1' : p ≤ g') (h2' : r' ≤ s) (h3' : g' < s) (A G B : Path) :
    fill g r A G B q = fill g' r' A G B q := by
  rcases lt_or_ge q p with h | h
  · rw [fill_left (h.le.trans h1), fill_left (h.le.trans h1')]
  · have h' : s < q := by
      by_contra hc
      exact hq ⟨h, not_lt.1 hc⟩
    rw [fill_right (h3.trans h') (h2.trans h'.le), fill_right (h3'.trans h') (h2'.trans h'.le)]

lemma fill_same {p s g r q : ℚ} (hq : q ∉ Icc p s) (h1 : p ≤ g) (h2 : r ≤ s) (h3 : g < s)
    (A G : Path) : fill g r A G A q = A q := by
  rcases lt_or_ge q p with h | h
  · rw [fill_left (h.le.trans h1)]
  · have h' : s < q := by
      by_contra hc
      exact hq ⟨h, not_lt.1 hc⟩
    rw [fill_right (h3.trans h') (h2.trans h'.le)]

lemma three_small {X : Type*} [MeasurableSpace X] {μ : Measure X} (hη : 0 ≤ η) {N₁ N₂ N₃ : Set X}
    (h1 : μ N₁ ≤ ENNReal.ofReal η) (h2 : μ N₂ ≤ ENNReal.ofReal η) (h3 : μ N₃ ≤ ENNReal.ofReal η) :
    μ (N₁ ∪ N₂ ∪ N₃) ≤ ENNReal.ofReal (3 * η) := by
  refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) le_rfl).trans ?_)
  rw [show 3 * η = η + η + η by ring, ENNReal.ofReal_add (by linarith) hη,
    ENNReal.ofReal_add hη hη]
  gcongr

lemma snd_set {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] (μ : Measure X) (ν : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Set Z) :
    (μ.prod ν) {p | p.2 ∈ s} = ν s := by
  have : {p : X × Z | p.2 ∈ s} = univ ×ˢ s := by ext p; simp
  rw [this, Measure.prod_prod, measure_univ, one_mul]

lemma third_law {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] (μ : Measure X)
    (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : X × Z × Path => p.2.2) (μ.prod (ν.prod β)) β :=
  measurePreserving_snd.comp (μb := ν.prod β) measurePreserving_snd

/-- The cell number k, in the world of the reverse input. -/
theorem cell_A (T : Tests ψ φ C) (fr : Frame w z₀ M ρ l m₀ n) (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε)
    (cm : Calm κ₁ κ' β w M Δ η) (hη : 0 ≤ η) (hΔ : 0 ≤ Δ) {z : ℚ} (z1 : z₀ ≤ z)
    (z2 : (z : ℝ) + w ≤ 2 * M + 2 * w) {U : Path} {V : Fin m → Path}
    (bU : BddAbove (U '' inner M)) (bV : ∀ i, BddAbove (V i '' outer M)) {x : ℚ} {y : Fin m → ℚ}
    (st : Sites w M Δ U V z x y) :
    |∫ p, crossed ψ φ (inner M) (outer M) U V
        (fill (z + w) (z + w + 2 * w) p.2.2 p.2.2 (back p.1 (out p.2.1 p.2.2)))
        (fill z (z + 2 * w) p.2.2 p.2.2 (back p.1 (out p.2.1 p.2.2)))
        (out p.2.1 p.2.2) (fill (z - 3 * w) (z + 5 * w) (out p.2.1 p.2.2) p.2.2 (out p.2.1 p.2.2))
          ∂κ'.prod (κ₁.prod β)| ≤
      4 * C * Δ ^ 2 * ∑ i, β.real (both (inner M) (outer M) U (V i) Δ x (y i)) + 12 * C * η := by
  have C0 := T.pos
  have w0 := fr.w0
  have w0' : (0 : ℝ) < w := by exact_mod_cast w0
  have M0 : 0 < M := by linarith [fr.wM]
  have z1' : (z₀ : ℝ) ≤ z := by exact_mod_cast z1
  have law := third_law (β := β) κ' κ₁
  have small := three_small hη ((snd_set κ' (κ₁.prod β) _).trans_le ((snd_set κ₁ β _).trans_le
    cm.osc)) ((snd_set κ' (κ₁.prod β) _).trans_le cm.near₁) (cm.back_out kit)
  have bd := law.quasiMeasurePreserving.ae cm.bdd
  refine (cell_integral (c := 4 * C * Δ ^ 2) (K := 4 * C) (η := 3 * η) law.measurable law.map_eq
    (by linarith) (by linarith) (by positivity) (fun p => crossed_bound T U V _ _ _ _) small
    (fun i => both_meas (inner M) (outer M) U (V i) Δ x (y i))
    (bd.mono fun p hb hp => ?_)).trans (by linarith)
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have cY : ∀ q ∈ outer M, |out p.2.1 p.2.2 q - p.2.2 q| ≤ Δ :=
    fun q hq => (h2 q hq).trans (by linarith)
  have cB : ∀ q ∈ outer M, |back p.1 (out p.2.1 p.2.2) q - p.2.2 q| ≤ Δ := fun q hq => by
    refine (abs_sub_le _ (out p.2.1 p.2.2 q) _).trans ?_
    linarith [h2 q hq, h3 q hq]
  have cG : ∀ q ∈ outer M, |p.2.2 q - p.2.2 q| ≤ Δ := fun q _ => by simpa using hΔ
  have b1 : z ∈ box M := ⟨by linarith [fr.low, fr.wM], by linarith [fr.wM]⟩
  have b2 : z + w ∈ box M := by
    constructor <;> push_cast <;> linarith [fr.low, fr.wM]
  have b3 : z - 3 * w ∈ box M := by
    constructor <;> push_cast <;> linarith [fr.low, fr.wM]
  refine fills T fr bU bV st hΔ hb h1 (fill_near w0 hΔ h1 b2 (by linarith) M0 cG cB)
    (fill_near w0 hΔ h1 b1 (by linarith) M0 cG cB) cY
    (fill_near w0 hΔ h1 b3 (by linarith) M0 cY cY) (fun q hq => ?_) fun q hq => ?_
  · exact fill_off hq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) _ _ _
  · exact (fill_same hq (by linarith) (by linarith) (by linarith) _ _).symm

/-- The cell number k, in the world of two independent kernels. -/
theorem cell_B (T : Tests ψ φ C) (fr : Frame w z₀ M ρ l m₀ n) (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε)
    (cm : Calm κ₁ κ' β w M Δ η) (hη : 0 ≤ η) (hΔ : 0 ≤ Δ) {z : ℚ} (z1 : z₀ ≤ z)
    (z2 : (z : ℝ) + w ≤ 2 * M + 2 * w) {U : Path} {V : Fin m → Path}
    (bU : BddAbove (U '' inner M)) (bV : ∀ i, BddAbove (V i '' outer M)) {x : ℚ} {y : Fin m → ℚ}
    (st : Sites w M Δ U V z x y) :
    |∫ p, crossed ψ φ (inner M) (outer M) U V
        (fill (z + w) (z + w + 2 * w) p.2.2 p.2.2 p.2.2) p.2.2
        (fill (z - 3 * w) (z + 5 * w) (out p.1 p.2.2) p.2.2 (out p.2.1 p.2.2))
        (fill (z + w - 3 * w) (z + w + 5 * w) (out p.1 p.2.2) p.2.2 (out p.2.1 p.2.2))
          ∂κ₁.prod (κ₂.prod β)| ≤
      4 * C * Δ ^ 2 * ∑ i, β.real (both (inner M) (outer M) U (V i) Δ x (y i)) + 12 * C * η := by
  have C0 := T.pos
  have w0 := fr.w0
  have w0' : (0 : ℝ) < w := by exact_mod_cast w0
  have M0 : 0 < M := by linarith [fr.wM]
  have z1' : (z₀ : ℝ) ≤ z := by exact_mod_cast z1
  have law := third_law (β := β) κ₁ κ₂
  have mp : MeasurePreserving (fun p : Ker × Ker × Path => (p.1, p.2.2)) (κ₁.prod (κ₂.prod β))
      (κ₁.prod β) := (MeasurePreserving.id κ₁).prod measurePreserving_snd
  have mS : MeasurableSet {z : Ker × Path | ¬ Close M Δ (out z.1 z.2) z.2} :=
    (close_meas (by fun_prop) measurable_snd M Δ).compl
  have small := three_small hη ((snd_set κ₁ (κ₂.prod β) _).trans_le ((snd_set κ₂ β _).trans_le
    cm.osc)) ((mp.measure_preimage mS.nullMeasurableSet).trans_le cm.near₁)
    ((snd_set κ₁ (κ₂.prod β) _).trans_le (cm.near₂ kit))
  have bd := law.quasiMeasurePreserving.ae cm.bdd
  refine (cell_integral (c := 4 * C * Δ ^ 2) (K := 4 * C) (η := 3 * η) law.measurable law.map_eq
    (by linarith) (by linarith) (by positivity) (fun p => crossed_bound T U V _ _ _ _) small
    (fun i => both_meas (inner M) (outer M) U (V i) Δ x (y i))
    (bd.mono fun p hb hp => ?_)).trans (by linarith)
  simp only [mem_union, mem_ofPred_eq, mem_preimage, not_or, not_not] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have c1 : ∀ q ∈ outer M, |out p.1 p.2.2 q - p.2.2 q| ≤ Δ :=
    fun q hq => (h2 q hq).trans (by linarith)
  have c2 : ∀ q ∈ outer M, |out p.2.1 p.2.2 q - p.2.2 q| ≤ Δ :=
    fun q hq => (h3 q hq).trans (by linarith)
  have cG : ∀ q ∈ outer M, |p.2.2 q - p.2.2 q| ≤ Δ := fun q _ => by simpa using hΔ
  have b2 : z + w ∈ box M := by
    constructor <;> push_cast <;> linarith [fr.low, fr.wM]
  have b3 : z - 3 * w ∈ box M := by
    constructor <;> push_cast <;> linarith [fr.low, fr.wM]
  have b4 : z + w - 3 * w ∈ box M := by
    constructor <;> push_cast <;> linarith [fr.low, fr.wM]
  refine fills T fr bU bV st hΔ hb h1 (fill_near w0 hΔ h1 b2 (by linarith) M0 cG cG) cG
    (fill_near w0 hΔ h1 b3 (by linarith) M0 c1 c2) (fill_near w0 hΔ h1 b4 (by linarith) M0 c1 c2)
    (fun q hq => ?_) fun q hq => ?_
  · exact fill_same hq (by linarith) (by linarith) (by linarith) _ _
  · exact fill_off hq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) _ _ _

/-- The tests for the first kernel and for the second one. -/
def pairMean (ψ : ℝ → ℝ) (φ : (Fin m → ℝ) → ℝ) (κ : Measure Ker) (β : Measure Path) (M : ℝ)
    (U : Path) (V : Fin m → Path) : ℝ :=
  ∫ z, duo ψ φ (inner M) (outer M) U V z.2 (out z.1 z.2) ∂κ.prod β

lemma duo_int (T : Tests ψ φ C) {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (E E' : Set ℚ) (U : Path) (V : Fin m → Path) {f g : X → Path}
    (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun x => duo ψ φ E E' U V (f x) (g x)) μ := by
  have m : Measurable fun x => duo ψ φ E E' U V (f x) (g x) :=
    duo_comp (U := fun _ => U) (V := fun _ => V) T.cψ T.cφ measurable_const
      (fun _ => measurable_const) hf hg
  have b (x : X) : ‖duo ψ φ E E' U V (f x) (g x)‖ ≤ C := by
    rw [Real.norm_eq_abs, duo]
    exact T.bound _ _
  exact (integrable_const C).mono' m.aestronglyMeasurable (.of_forall b)

/-- A shift invariant function of the reverse profile and its output, one step back. -/
lemma reverse_one (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) {f : Path × Path → ℝ} (mf : Measurable f)
    (sh : ∀ X Y c, f (drop X c, drop Y c) = f (X, Y)) :
    ∫ p, f (back p.1 (out p.2.1 p.2.2), out p.2.1 p.2.2) ∂κ'.prod (κ₁.prod β) =
      ∫ z, f (back z.1 z.2, z.2) ∂κ'.prod β := by
  have mp : MeasurePreserving (fun p : Ker × Ker × Path => (p.1, pin 0 (out p.2.1 p.2.2)))
      (κ'.prod (κ₁.prod β)) (κ'.prod β) :=
    (MeasurePreserving.id κ').prod (g := fun z : Ker × Path => pin 0 (out z.1 z.2))
      ⟨by fun_prop, kit.still₁⟩
  have m : Measurable fun z : Ker × Path => f (back z.1 z.2, z.2) := mf.comp (by fun_prop)
  rw [← mp.map_eq, integral_map mp.measurable.aemeasurable m.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have e : back p.1 (pin 0 (out p.2.1 p.2.2)) = drop (back p.1 (out p.2.1 p.2.2))
      (out p.2.1 p.2.2 0) := backW_shift univ 0 p.1 _ _
  have e' : pin 0 (out p.2.1 p.2.2) = drop (out p.2.1 p.2.2) (out p.2.1 p.2.2 0) := rfl
  have h := sh (back p.1 (out p.2.1 p.2.2)) (out p.2.1 p.2.2) (out p.2.1 p.2.2 0)
  rw [← e, ← e'] at h
  exact h.symm

/-- The reversible pair, for a shift invariant function. -/
lemma reverse_two (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) {f : Path × Path → ℝ} (mf : Measurable f)
    (sh : ∀ X Y c, f (drop X c, drop Y c) = f (X, Y)) :
    ∫ z, f (back z.1 z.2, z.2) ∂κ'.prod β = ∫ z, f (z.2, out z.1 z.2) ∂κ₂.prod β := by
  have mb : Measurable fun z : Ker × Path => back z.1 z.2 := by fun_prop
  have mp' : Measurable fun z : Ker × Path => (pin 0 (back z.1 z.2), drop z.2 (back z.1 z.2 0)) :=
    (pin_comp mb 0).prodMk (drop_comp measurable_snd ((measurable_pi_apply 0).comp mb))
  have h : ∫ x, f x ∂(κ₂.prod β).map (fun z => (z.2, act univ 0 z.1 z.2)) =
      ∫ x, f x ∂(κ'.prod β).map fun z => (pin 0 (back z.1 z.2), drop z.2 (back z.1 z.2 0)) :=
    congrArg (fun ν => ∫ x, f x ∂ν) kit.pair
  rw [integral_map (by fun_prop) mf.aestronglyMeasurable,
    integral_map mp'.aemeasurable mf.aestronglyMeasurable] at h
  refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) h.symm
  exact (sh (back z.1 z.2) z.2 (back z.1 z.2 0)).symm

/-- The reverse input of the output of the first kernel has the law of the second pair. -/
lemma reverse_mean (T : Tests ψ φ C) (kit : Kit κ₁ κ₂ κ' β w ρ l m₀ ε) (U : Path)
    (V : Fin m → Path) :
    ∫ p, duo ψ φ (inner M) (outer M) U V (back p.1 (out p.2.1 p.2.2)) (out p.2.1 p.2.2)
      ∂κ'.prod (κ₁.prod β) = pairMean ψ φ κ₂ β M U V := by
  have mf : Measurable fun x : Path × Path => duo ψ φ (inner M) (outer M) U V x.1 x.2 :=
    duo_comp (U := fun _ => U) (V := fun _ => V) T.cψ T.cφ measurable_const
      (fun _ => measurable_const) measurable_fst measurable_snd
  have sh (X Y c) := duo_drop ψ φ (inner M) (outer M) U V X Y c
  exact (reverse_one kit mf sh).trans (reverse_two kit mf sh)

end Sums

end TetrominoDeposition.Goe.Jump
