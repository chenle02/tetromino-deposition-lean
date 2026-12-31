/-
Le Chen. II, Chapter 20. Square adaptation of Sh.UprightRatiosProofCopies.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Reader
public import TetrominoDeposition.Cell.TwoProfiles.Search.Routes
public import TetrominoDeposition.Mix.PathSumCount

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.PhysicalScale

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Strip

open Cell Endgame Function Cell.PhysicalConfinement Cell.Chord
open scoped ENNReal

section
/-- Translate every route by the same physical delay and integer shift. -/
def Transport (X Y : Counts × Marks) (a : Time) (k : ℤ) : Prop :=
  ∀ (s t : Time), s ≤ t → ∀ (x y q : ℤ) (cs : List ℤ),
    word X.1 X.2 s y (Ioc s t) cs x q ↔
    word Y.1 Y.2 (a+s) (y+k) (Ioc (a+s) (a+t)) cs (x+k) q

variable {X Y : Counts × Marks} {a t r : Time} {k x y q p : ℤ} {cs : List ℤ}

lemma Transport.window (h : Transport X Y a k) (t : Time) (x y q : ℤ) (cs : List ℤ) :
    word X.1 X.2 0 y (Ioc 0 t) cs x q ↔
    word Y.1 Y.2 a (y+k) (Ioc a (a+t)) cs (x+k) q := by
  simpa only [add_zero] using h 0 t bot_le x y q cs

lemma Transport.ordinary (h : Transport X Y a k) (hr : r ≤ t) :
    sqModOrdCut X.1 X.2 0 t cs x y q r p ↔
    sqModOrdCut Y.1 Y.2 a (a+t) cs (x+k) (y+k) q (a+r) (p+k) := by
  unfold sqModOrdCut
  simp only [h r t hr, h.window]

/-- A left neighbourhood of the physical cut stays on the same side of
the cut under a restart. At the left endpoint use the ordinary split. -/
lemma Transport.cut (h : Transport X Y a k) (hr : r ≤ t) (e : Bool) :
    sqModCutPos X.1 X.2 0 t cs x y q r e p ↔
    sqModCutPos Y.1 Y.2 a (a+t) cs (x+k) (y+k) q (a+r) e (p+k) := by
  cases e
  · exact h.ordinary hr
  simp only [sqModCutPos, h.ordinary hr, add_eq_left]
  apply or_congr_right
  constructor
  · rintro ⟨r₀,_,hr₀,h₀⟩
    refine ⟨a + r₀, le_self_add, add_lt_add_right hr₀ _, ?_⟩
    intro R hR hRr haR
    obtain ⟨r',rfl⟩ := exists_add_of_le haR
    have h' := (add_lt_add_iff_left a).mp hRr
    exact (h.ordinary (h'.le.trans hr)).mp
      (h₀ r' ((add_le_add_iff_left a).mp hR) h' bot_le)
  rintro ⟨R,hR,hr₀,h₀⟩
  obtain ⟨r₀,rfl⟩ := exists_add_of_le hR
  refine ⟨r₀,bot_le,(add_lt_add_iff_left a).mp hr₀,?_⟩
  intro r' h₁ h₂ _
  exact (h.ordinary (h₂.le.trans hr)).mpr
    (h₀ (a+r') (add_le_add_right h₁ _) (add_lt_add_right h₂ _) le_self_add)

variable {X Y : Counts × Marks} {a t : Time} {k x y q : ℤ} {cs : List ℤ}

private lemma relative_position (z b : ℝ) (a t r : Time) (p k : ℤ) :
    (↑(p+k) : ℝ) - (z+k) - modBackAge a t (a+r) * b ^ 2 / (t : ℝ) =
      p - z - modBackAge 0 t r * b ^ 2 / (t : ℝ) := by
  simp only [modBackAge, Int.cast_add, NNReal.coe_add, NNReal.coe_zero]
  ring

lemma Transport.strip (h : Transport X Y a k) (z b ζ : ℝ) :
    sqInPhysicalStrip X.1 X.2 0 t z b ζ cs x y q ↔
      sqInPhysicalStrip Y.1 Y.2 a t (z+k) b ζ cs (x+k) (y+k) q := by
  unfold sqInPhysicalStrip
  simp only [zero_add]
  constructor
  · intro hX R e P hR hcut
    obtain ⟨r,rfl⟩ := exists_add_of_le hR.1
    obtain ⟨p,rfl⟩ : ∃ p, P = p+k := ⟨P-k, by omega⟩
    have hr := (add_le_add_iff_left a).mp hR.2
    rw [relative_position]
    exact hX r e p ⟨bot_le,hr⟩ ((h.cut hr e).mpr hcut)
  intro hY r e p hr hcut
  rw [← relative_position z b a t r p k]
  exact hY (a+r) e (p+k) ⟨le_self_add, add_le_add_right hr.2 a⟩ ((h.cut hr.2 e).mp hcut)

lemma Transport.values (h : Transport X Y a k) (t : Time) (z v₀ b ζ K : ℝ) :
    sqPhysicalStripValues X.1 X.2 0 t z v₀ b ζ K =
      sqPhysicalStripValues Y.1 Y.2 a t (z+k) v₀ b ζ K := by
  ext u
  simp only [sqPhysicalStripValues,mem_insert_iff,mem_ofPred_eq,zero_add]
  apply or_congr_right
  constructor
  · rintro ⟨x,y,q,cs,hr,hs,hu⟩
    exact ⟨x+k,y+k,q,cs,(h.window t x y q cs).mp hr,(h.strip z b ζ).mp hs,hu⟩
  rintro ⟨X',Y',q,cs,hr,hs,hu⟩
  obtain ⟨x,rfl⟩ : ∃ x, X' = x+k := ⟨X'-k, by omega⟩
  obtain ⟨y,rfl⟩ : ∃ y, Y' = y+k := ⟨Y'-k, by omega⟩
  exact ⟨x,y,q,cs,(h.window t x y q cs).mpr hr,(h.strip z b ζ).mpr hs,hu⟩

lemma restart_values {X : Counts × Marks} (h : good X.1) (w t : Time) (z v₀ b ζ K : ℝ) :
    sqPhysicalStripValues (resumeAt w X).1 (resumeAt w X).2 0 t z v₀ b ζ K =
      sqPhysicalStripValues X.1 X.2 w t z v₀ b ζ K := by
  have hm : Transport (resumeAt w X) X w 0 := by
    intro s r hs x y q cs
    simpa only [add_zero] using word_restart (cs := cs) (x := x) (y := y) (q := q) h.1 X.2 w s r
  simpa only [Int.cast_zero, add_zero] using hm.values t z v₀ b ζ K

end

def StripCopies.{u} : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N →
    ∀ (w t : Time) (v₀ b ζ K : ℝ), 0 < (t : ℝ) → 0 < b → 0 < ζ → 1 < ζ * b ^ 2 →
      let k : ℤ := ⌈9 * ζ * b ^ 2⌉
      ∃ Y : ℝ → Ω → ℝ, ∀ z : ℝ,
        Measurable (Y z) ∧
        (∀ᵐ ω ∂P, IsGreatest
          (sqPhysicalStripValues (N ω) PhysicalScale.M w t z v₀ b ζ K) (Y z ω)) ∧
        IndepFun (Y z) (Y (z + k)) P ∧ IdentDistrib (Y z) (Y (z + k)) P P

def givesMaximum (t : Time) (z v₀ b ζ K : ℝ) (F : Film → ℝ) :=
  ∀ f : Film, good (frames f) →
    IsGreatest (sqPhysicalStripValues (frames f) PhysicalScale.M 0 t z v₀ b ζ K) (F f)

lemma on_films (hr : StripReader) {t : Time} (ht : 0 < (t : ℝ))
    (v₀ b ζ K : ℝ) (hb : 0 < b) (hζ : 0 < ζ) :
    ∃ F : ℝ → Film → ℝ, ∀ z : ℝ, Measurable (F z) ∧
      givesMaximum t z v₀ b ζ K (F z) ∧ readsOn t z b ζ (F z) := by
  choose G hG using fun z => hr t ht z v₀ b ζ K hb hζ
  refine ⟨fun z => G z ∘ readBits, fun z => ⟨(hG z).1.comp readBits_meas, ?_, ?_⟩⟩
  · intro f hf
    exact (hG z).2.1 (readBits f) hf
  intro f g hf hg he
  exact (hG z).2.2 (readBits f) (readBits g) hf hg he

lemma roll_route {f : Film} {s : Time} {y : ℤ} {w : Set Time}
    {x q : ℤ} {cs : List ℤ}
    (h : word (frames f) PhysicalScale.M s y w cs x q) (k : ℤ) :
    word (frames (roll k f)) PhysicalScale.M s (y+k) w cs (x+k) q := by
  obtain ⟨⟨d,hd⟩,rfl⟩ := h
  have hr := TwoProfiles.route_shift hd (-k)
  rw [sub_neg_eq_add,sub_neg_eq_add] at hr
  exact ⟨⟨_,hr⟩,rfl⟩

lemma roll_moves (f : Film) (k : ℤ) :
    Transport (frames f,PhysicalScale.M) (frames (roll k f),PhysicalScale.M) 0 k := by
  intro s t _ x y q cs
  simp only [zero_add]
  refine ⟨fun h => roll_route h k, fun h => ?_⟩
  have hr := roll_route (f := roll k f) h (-k)
  rw [roll_sum,neg_add_cancel,roll_zero,add_neg_cancel_right,add_neg_cancel_right] at hr
  exact hr

lemma strip_same_law {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hc : MarkedClocks α ρ frames flags) {t : Time} {z v₀ b ζ K : ℝ} {k : ℤ}
    {F G : Film → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hf : givesMaximum t z v₀ b ζ K F) (hg : givesMaximum t (z+k) v₀ b ζ K G) :
    IdentDistrib F G ρ ρ := by
  have hp := roll_mp hc k
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq hF.aemeasurable ?_)
    (ramp_pull hp hG.aemeasurable)
  filter_upwards [film_ready hc,hp.quasiMeasurePreserving.ae (film_ready hc)] with f h₁ h₂
  have h := (roll_moves f k).values t z v₀ b ζ K
  have hm := hf f h₁.1
  change sqPhysicalStripValues (frames f) PhysicalScale.M 0 t z v₀ b ζ K =
    sqPhysicalStripValues (frames (roll k f)) PhysicalScale.M 0 t (z+k) v₀ b ζ K at h
  rw [h] at hm
  exact hm.unique (hg _ h₂.1)

/-- One family of readers on the given clocks, with the same choice of
reader for both occurrences of each centre. The restart preserves all
route words on the window, including cuts exactly at either end. -/
theorem stripCopies.{u} (hr : StripReader) : StripCopies.{u} := by
  intro Ω _ P _ N hc w t v₀ b ζ K ht hb hζ hw k
  obtain ⟨ρ,hρ,hcρ,f,hf,he⟩ := build_model (Mix.plain_clocks hc)
  let g := late w ∘ f
  have hp : MeasurePreserving g P ρ := (late_mp hcρ w).comp hf
  obtain ⟨F,hF⟩ := on_films hr ht v₀ b ζ K hb hζ
  refine ⟨fun z => F z ∘ g, fun z => ⟨(hF z).1.comp hp.measurable, ?_, ?_, ?_⟩⟩
  · filter_upwards [he,hf.quasiMeasurePreserving.ae (film_ready hcρ),
      hp.quasiMeasurePreserving.ae (film_ready hcρ)] with ω he' h₁ h₂
    have hv := (hF z).2.1 (g ω) h₂.1
    change IsGreatest (sqPhysicalStripValues (resumeAt w (frames (f ω),PhysicalScale.M)).1
      (resumeAt w (frames (f ω),PhysicalScale.M)).2 0 t z v₀ b ζ K) (F z (g ω)) at hv
    have he₁ : frames (f ω) = N ω := congrArg Prod.fst he'
    rw [restart_values (X := (frames (f ω),PhysicalScale.M)) h₁.1,he₁] at hv
    exact hv
  · apply (indep_pull_iff hp (hF z).1 (hF (z+k)).1).mpr
    exact strip_independent hcρ ht hw (Int.le_ceil _)
      (hF z).1 (hF (z+k)).1 (hF z).2.2 (hF (z+k)).2.2
  exact (ramp_pull hp (hF z).1.aemeasurable).trans
    ((strip_same_law hcρ (hF z).1 (hF (z+k)).1 (hF z).2.1 (hF (z+k)).2.1).trans
      (ramp_pull hp (hF (z+k)).1.aemeasurable).symm)

end Strip

end TetrominoDeposition.Sh.PhysicalScale
