/-
Le Chen. The edge chord, module 10 (paired flat winners), part 3: translation and reflection.
The picture of one window seen from two outputs (offsets of the chosen starts and flat
rewards) has a law invariant under translation; the reflection through the midpoint of the
outputs exchanges the two tie rules, keeps the separation step and negates the reward
difference. Book, Chapter 14: "Both coordinates are martingales by translation and
independence of the next interval.
-/
module

public import TetrominoDeposition.Cell.Edge.PairedOrder

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical
open Chord

/-! ### Identifying a least or a greatest element -/

section Extremes

variable {X : Type*} [MeasurableSpace X] {p : X → ℤ → Prop} {G : X} {x : ℤ}

omit [MeasurableSpace X] in
lemma lowest_eq (hx : p G x) (hmin : ∀ y, p G y → x ≤ y) : lowest p G = x := by
  have h := lowest_spec ⟨x, hx⟩ ⟨x.natAbs, fun y hy => by have := hmin y hy; omega⟩
  have h1 := h.2 x hx
  have h2 := hmin _ h.1
  omega

omit [MeasurableSpace X] in
lemma highest_eq (hx : p G x) (hmax : ∀ y, p G y → y ≤ x) : highest p G = x := by
  have h := highest_spec ⟨x, hx⟩ ⟨x.natAbs, fun y hy => by have := hmax y hy; omega⟩
  have h1 := h.2 x hx
  have h2 := hmax _ h.1
  omega

end Extremes

/-! ### Translation and reflection of a window -/

section Pointwise

variable {g : Film}

/-- The reflection z ↦ m − z of a film. -/
def refl (m : ℤ) (G : Film) : Film := roll m (flipFilm G)

lemma refl_meas (m : ℤ) : Measurable (refl m) := (roll_meas m).comp flipFilm_meas

lemma refl_early (m : ℤ) (l : Time) (f : Film) : refl m (early l f) = early l (refl m f) := by
  rw [refl, ← flip_early, roll_early]; rfl

lemma isWin_roll (hg : readyFilm g) (l : Time) (k a x : ℤ) :
    isWin l (a + k) (roll k (early l g)) (x + k) ↔ isWin l a (early l g) x := by
  have hs := fun x y q => shift_probe hg 0 l k x y q
  rw [excerpt_zero'] at hs
  constructor
  · rintro ⟨q, hp, hmax⟩
    refine ⟨q, (hs x a q).mp hp, fun x' q' h => hmax (x' + k) q' ((hs x' a q').mpr h)⟩
  · rintro ⟨q, hp, hmax⟩
    refine ⟨q, (hs x a q).mpr hp, fun x' q' h => ?_⟩
    rw [show x' = (x' - k) + k by ring] at h
    exact hmax (x' - k) q' ((hs (x' - k) a q').mp h)

/-- Translation of the tie rules. -/
theorem tsel_roll (hg : readyFilm g) (c : Bool) (l : Time) (k a : ℤ) :
    tsel c l (roll k (early l g)) (a + k) = tsel c l (early l g) a + k := by
  obtain ⟨hw, hext⟩ := tsel_spec hg c l a
  have hw' : isWin l (a + k) (roll k (early l g)) (tsel c l (early l g) a + k) :=
    (isWin_roll hg l k a _).mpr hw
  have back : ∀ y, isWin l (a + k) (roll k (early l g)) y → isWin l a (early l g) (y - k) := by
    intro y hy
    rw [show y = (y - k) + k by ring] at hy
    exact (isWin_roll hg l k a _).mp hy
  cases c
  · refine lowest_eq hw' fun y hy => ?_
    have := hext _ (back y hy)
    simp only [Bool.false_eq_true, ite_false] at this
    omega
  · refine highest_eq hw' fun y hy => ?_
    have := hext _ (back y hy)
    simp only [ite_true] at this
    omega

/-- Translation of the flat reward. -/
lemma fr_roll (hg : readyFilm g) (l : Time) (k a : ℤ) :
    fr l (roll k (early l g)) (a + k) = fr l (early l g) a := by
  rw [fr, roll_early]
  exact pathTop_roll_early hg l k a

/-- The probe of the reflected window. -/
lemma probe_refl (hg : readyFilm g) (hg' : readyFilm (flipFilm g)) (l : Time) (m x y q : ℤ) :
    probe (initialWindow l) x y q (tape (refl m (early l g))) ↔
      probe (initialWindow l) (m - x) (m - y) q (tape (early l g)) := by
  have hs := shift_probe hg' 0 l m (x - m) (y - m) q
  rw [excerpt_zero', show x - m + m = x by ring, show y - m + m = y by ring] at hs
  have e : refl m (early l g) = roll m (early l (flipFilm g)) := by
    rw [refl, flip_early]
  rw [e, hs, probe_early_iff hg', probe_early_iff hg, flip_passage]
  rw [show -(x - m) = m - x by ring, show -(y - m) = m - y by ring]

lemma isWin_refl (hg : readyFilm g) (hg' : readyFilm (flipFilm g)) (l : Time) (m y x : ℤ) :
    isWin l y (refl m (early l g)) x ↔ isWin l (m - y) (early l g) (m - x) := by
  have hp := fun x q => probe_refl hg hg' l m x y q
  constructor
  · rintro ⟨q, h, hmax⟩
    refine ⟨q, (hp x q).mp h, fun x' q' h' => hmax (m - x') q' ((hp _ q').mpr ?_)⟩
    rwa [show m - (m - x') = x' by ring]
  · rintro ⟨q, h, hmax⟩
    exact ⟨q, (hp x q).mpr h, fun x' q' h' => hmax (m - x') q' ((hp x' q').mp h')⟩

/-- The reflection z ↦ m − z exchanges the two tie rules. -/
theorem tsel_refl (hg : readyFilm g) (hg' : readyFilm (flipFilm g)) (c : Bool) (l : Time)
    (m y : ℤ) :
    tsel c l (refl m (early l g)) y = m - tsel (!c) l (early l g) (m - y) := by
  obtain ⟨hw, hext⟩ := tsel_spec hg (!c) l (m - y)
  have hw' : isWin l y (refl m (early l g)) (m - tsel (!c) l (early l g) (m - y)) := by
    rw [isWin_refl hg hg', show m - (m - tsel (!c) l (early l g) (m - y)) =
      tsel (!c) l (early l g) (m - y) by ring]
    exact hw
  cases c
  · refine lowest_eq hw' fun z hz => ?_
    have := hext _ ((isWin_refl hg hg' l m y z).mp hz)
    simp only [Bool.not_false, ite_true] at this ⊢
    omega
  · refine highest_eq hw' fun z hz => ?_
    have := hext _ ((isWin_refl hg hg' l m y z).mp hz)
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at this ⊢
    omega

/-- The reflection z ↦ m − z moves the flat reward from m − y to y. -/
lemma fr_refl (hg : readyFilm g) (hg' : readyFilm (flipFilm g)) (l : Time) (m y : ℤ) :
    fr l (refl m (early l g)) y = fr l (early l g) (m - y) := by
  classical
  unfold fr pathTop
  have e : ∀ x q : ℤ, (if probe (initialWindow l) x y q (tape (refl m (early l g))) then
      (q : ℝ) else 0) = (if probe (initialWindow l) (m - x) (m - y) q (tape (early l g)) then
      (q : ℝ) else 0) := fun x q => if_congr (probe_refl hg hg' l m x y q) rfl rfl
  simp only [e]
  exact (Equiv.subLeft m).iSup_comp
    (g := fun x => ⨆ q : ℤ, if probe (initialWindow l) x (m - y) q (tape (early l g)) then
      (q : ℝ) else 0)

end Pointwise

/-! ### The picture of a window seen from two outputs -/

section Picture

/-- Offsets of the chosen starts and flat rewards at the outputs a and b, under the tie rule
of the coin value c. -/
def pic (c : Bool) (l : Time) (G : Film) (a b : ℤ) : (ℤ × ℝ) × (ℤ × ℝ) :=
  ((tsel c l G a - a, fr l G a), (tsel c l G b - b, fr l G b))

lemma pic_meas (c : Bool) (l : Time) (a b : ℤ) : Measurable fun G => pic c l G a b := by
  have h : ∀ z : ℤ, Measurable fun G => tsel c l G z - z := fun z =>
    (measurable_of_countable fun w : ℤ => w - z).comp (tsel_meas c l z)
  exact ((h a).prodMk (fr_meas l a)).prodMk ((h b).prodMk (fr_meas l b))

/-- Swap the two outputs and negate the offsets: the effect of the reflection. -/
def swapNeg (p : (ℤ × ℝ) × (ℤ × ℝ)) : (ℤ × ℝ) × (ℤ × ℝ) :=
  ((-p.2.1, p.2.2), (-p.1.1, p.1.2))

lemma swapNeg_meas : Measurable swapNeg := by
  unfold swapNeg
  exact ((measurable_of_countable fun w : ℤ => -w).comp measurable_snd.fst |>.prodMk
    measurable_snd.snd).prodMk
    ((measurable_of_countable fun w : ℤ => -w).comp measurable_fst.fst |>.prodMk
      measurable_fst.snd)

variable {g : Film}

lemma pic_roll (hg : readyFilm g) (c : Bool) (l : Time) (k a b : ℤ) :
    pic c l (roll k (early l g)) (a + k) (b + k) = pic c l (early l g) a b := by
  simp only [pic, tsel_roll hg, fr_roll hg]
  congr 2 <;> ring

lemma pic_refl (hg : readyFilm g) (hg' : readyFilm (flipFilm g)) (c : Bool) (l : Time)
    (a b : ℤ) :
    pic c l (refl (a + b) (early l g)) a b = swapNeg (pic (!c) l (early l g) a b) := by
  simp only [pic, swapNeg, tsel_refl hg hg', fr_refl hg hg',
    show a + b - a = b by ring, show a + b - b = a by ring]
  congr 2 <;> ring

end Picture

/-! ### Laws on the window law -/

section Law

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure ρ] in
lemma win_integral (l : Time) {F : Film → ℝ} (hF : Measurable F) :
    ∫ G, F G ∂(pastLaw ρ l) = ∫ f, F (early l f) ∂ρ :=
  (mp_integral (save_early ρ l) hF).symm

lemma refl_mp (hcρ : MarkedClocks α ρ frames flags) (m : ℤ) : MeasurePreserving (refl m) ρ ρ :=
  (roll_mp hcρ m).comp (flip_mp hcρ)

lemma ready_flip (hcρ : MarkedClocks α ρ frames flags) :
    ∀ᵐ f ∂ρ, readyFilm f ∧ readyFilm (flipFilm f) := by
  filter_upwards [film_ready hcρ, (flip_mp hcρ).quasiMeasurePreserving.ae (film_ready hcρ)]
    with f h1 h2 using ⟨h1, h2⟩

/-- Translation in law of the two-output picture of a window. -/
theorem law_shift (hcρ : MarkedClocks α ρ frames flags) (c : Bool) (l : Time) (k a b : ℤ)
    {Ψ : (ℤ × ℝ) × (ℤ × ℝ) → ℝ} (hΨ : Measurable Ψ) :
    ∫ G, Ψ (pic c l G (a + k) (b + k)) ∂(pastLaw ρ l) =
      ∫ G, Ψ (pic c l G a b) ∂(pastLaw ρ l) := by
  have hm : ∀ a b, Measurable fun G => Ψ (pic c l G a b) := fun a b => hΨ.comp (pic_meas c l a b)
  rw [win_integral l (hm _ _), win_integral l (hm a b)]
  rw [← mp_integral (roll_mp hcρ k) (g := fun f => Ψ (pic c l (early l f) (a + k) (b + k)))
    ((hm (a + k) (b + k)).comp (early_meas l))]
  refine integral_congr_ae ?_
  filter_upwards [film_ready hcρ] with f hf
  simp only [← roll_early, pic_roll hf]

/-- Reflection through the midpoint of the outputs: the picture under the tie rule c has the law
of the swapped and negated picture under the other rule !c. -/
theorem law_refl (hcρ : MarkedClocks α ρ frames flags) (c : Bool) (l : Time) (a b : ℤ)
    {Ψ : (ℤ × ℝ) × (ℤ × ℝ) → ℝ} (hΨ : Measurable Ψ) :
    ∫ G, Ψ (pic c l G a b) ∂(pastLaw ρ l) =
      ∫ G, Ψ (swapNeg (pic (!c) l G a b)) ∂(pastLaw ρ l) := by
  have h1 : Measurable fun G => Ψ (pic c l G a b) := hΨ.comp (pic_meas c l a b)
  have h2 : Measurable fun G => Ψ (swapNeg (pic (!c) l G a b)) :=
    hΨ.comp (swapNeg_meas.comp (pic_meas (!c) l a b))
  rw [win_integral l h1, win_integral l h2]
  rw [← mp_integral (refl_mp hcρ (a + b)) (g := fun f => Ψ (pic c l (early l f) a b))
    (h1.comp (early_meas l))]
  refine integral_congr_ae ?_
  filter_upwards [ready_flip hcρ] with f hf
  simp only [← refl_early, pic_refl hf.1 hf.2]

/-- The step of the separation, in sites, under the tie rule c. -/
def dpos (c : Bool) (l : Time) (G : Film) (a b : ℤ) : ℤ :=
  (tsel c l G b - b) - (tsel c l G a - a)

/-- The cross term (book, E_j[Δx Δy] = 0, in sites and raw rewards): averaged over the two values
of the coin, the separation step times the reward difference has mean zero. -/
theorem cross_zero (hcρ : MarkedClocks α ρ frames flags) (l : Time) (a b : ℤ) :
    ∑ c : Bool, ∫ G, (dpos c l G a b : ℝ) * (fr l G b - fr l G a) ∂(pastLaw ρ l) = 0 := by
  set Ψ : (ℤ × ℝ) × (ℤ × ℝ) → ℝ := fun p => ((p.2.1 - p.1.1 : ℤ) : ℝ) * (p.2.2 - p.1.2)
  have hΨ : Measurable Ψ := by
    have h1 : Measurable fun p : (ℤ × ℝ) × (ℤ × ℝ) => ((p.2.1 - p.1.1 : ℤ) : ℝ) :=
      (measurable_of_countable fun z : ℤ × ℤ => ((z.2 - z.1 : ℤ) : ℝ)).comp
        (measurable_fst.fst.prodMk measurable_snd.fst)
    exact h1.mul (measurable_snd.snd.sub measurable_fst.snd)
  have hodd : ∀ p, Ψ (swapNeg p) = -Ψ p := by
    intro p
    simp only [Ψ, swapNeg]
    push_cast
    ring
  have hI : ∀ c, ∫ G, (dpos c l G a b : ℝ) * (fr l G b - fr l G a) ∂(pastLaw ρ l) =
      ∫ G, Ψ (pic c l G a b) ∂(pastLaw ρ l) := fun c => rfl
  -- The reflection pairs a fixed coin value c with its flipped value !c (in the chain: a fixed
  -- coin word with the word flipped at the current step); the two integrals cancel.
  have hpair : ∫ G, Ψ (pic false l G a b) ∂(pastLaw ρ l) =
      -∫ G, Ψ (pic true l G a b) ∂(pastLaw ρ l) := by
    rw [law_refl hcρ false l a b hΨ, ← integral_neg]
    simp only [Bool.not_false, hodd]
  rw [Fintype.sum_bool, hI, hI, hpair]
  ring

end Law

end TetrominoDeposition.Cell.Edge
