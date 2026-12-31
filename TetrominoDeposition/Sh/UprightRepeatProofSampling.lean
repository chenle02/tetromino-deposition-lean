/-
Le Chen. T:sh-order, I10f. Reading a negative-time panel on one of two independent
copies. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightRepeatProofRead
public import TetrominoDeposition.Sh.UprightRepeatProofFaces
public import TetrominoDeposition.Sh.Anchor.Base
public import TetrominoDeposition.Shells.Selected.PatchSample
public import TetrominoDeposition.Mix.PathCount

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Repetition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales Shape)

open Graphical (Time Counts Clocks good)
open Anchor (axis axis_regular axis_meas)

variable {X Y : AxisZ} {a b : Layer} {A B J : Set ℤ} {r v : ℝ}

lemma negative_path {p : History} (he : X.2 = Y.2) (hb : time b ≤ 0)
    (hp : p.Across X none a b) : p.Across Y none a b := by
  refine Interior.cyl_persist (J := Set.univ) hp (fun _ _ => Set.mem_univ _) ?_
  intro t ht z _
  simp only [Launch, ite_eq_right (not_lt.mpr (ht.2.trans hb)), he]

lemma transfer {S : Scales} {F : Shape} {ε C t s z u : ℝ} {k : ℕ}
    (he : X.2 = Y.2) (ht : t+s ≤ 0)
    (hx : Ordinary.Estimate S v F ε C k t s z u X) :
    Ordinary.Estimate S v F ε C k t s z u Y := by
  constructor
  · intro p hp h₁ h₂ h₃
    have h : p.Across Y none p.first p.last := ⟨hp,rfl,rfl⟩
    exact hx.instant p (negative_path he.symm (h₂.trans ht) h).1 h₁ h₂ h₃
  · intro c d hc hd h₁ h₂ h₃ i j
    obtain ⟨low,up⟩ := hx.positive c d hc hd h₁ h₂ h₃ i j
    refine ⟨fun p hp => low p ⟨negative_path he.symm (h₂.trans ht) hp.1,hp.2⟩,?_⟩
    intro hcone hlen
    obtain ⟨p,hp,hw⟩ := up hcone hlen
    exact ⟨p,⟨negative_path he (h₂.trans ht) hp.1,hp.2⟩,hw⟩

lemma same_link {x s : ℝ} (he : X.2 = Y.2) (hu : x+s ≤ 0) :
    JoinedIn v x s r A B J X ↔ JoinedIn v x s r A B J Y := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p,negative_path he hu hp,h⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨p,negative_path he.symm hu hp,h⟩

lemma joined_univ (v a s r : ℝ) (A B : Set ℤ) (X : AxisZ) :
    JoinedIn v a s r A B univ X ↔ Joined v a s r A B X := by
  constructor
  · rintro ⟨p,h1,h2,h3,-,h4⟩; exact ⟨p,h1,h2,h3,h4⟩
  · rintro ⟨p,h1,h2,h3,h4⟩; exact ⟨p,h1,h2,h3,fun _ _ => mem_univ _,h4⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {e : Time} {s : ℝ}

def copies (N : Ω → Counts) : Ω × Ω → AxisZ :=
  let f := Cell.stored N (fun _ => full)
  Prod.map f f

lemma marked (hn : Clocks P N) : MarkedClocks 1 P N (fun _ => full) :=
  Mix.all_marked hn

lemma quiet (hn : Clocks P N) {t : ℝ} (ht : t ≤ 0) :
    ∀ᵐ ω ∂P, ∀ z, ¬ Launch (axis (N ω)) t z := by
  filter_upwards [Selected.half_quiet_ae (marked hn) (|t|).toNNReal] with ω h z
  rw [Launch, ite_eq_right (not_lt.mpr ht)]
  exact h z

lemma on_panel (hn : Clocks P N) (hab : panel e 1 s a b) (hs : 0 < s) :
    ∀ᵐ ω ∂P, BarrierLink v r a b A B J (N ω) ↔
      JoinedIn v (-((e:ℝ)+s)) s r A B J (axis (N ω)) := by
  have hu : -((e:ℝ)+s)+s ≤ 0 := by linarith [NNReal.coe_nonneg e]
  have ht : -((e:ℝ)+s) ≤ 0 := by linarith
  filter_upwards [quiet hn ht, quiet hn hu] with ω hq hq'
  exact canonical hab.1.1 hab.1.2.1 hab.1.2.2.1 (by simpa using hab.2.1)
    (by rw [hab.2.2];ring) hq hq'

lemma bad_meas (hn : Clocks P N) (hab : panel e 1 s a b) (hs : 0 < s)
    (hg : ∀ᵐ ω ∂P, good (N ω)) :
    NullMeasurableSet {ω | ¬ BarrierLink v r a b A B J (N ω)} P := by
  obtain ⟨E,hE,hr⟩ := joined_read v (-((e:ℝ)+s)) s r A B J
  refine ((hE.preimage (axis_meas.comp hn.1)).compl.nullMeasurableSet).congr ?_
  filter_upwards [hg, on_panel (v := v) (r := r) (A := A) (B := B) (J := J) hn hab hs]
    with ω hω hp
  exact not_congr ((hr _ (axis_regular hω.1)).trans hp.symm)

lemma lift_snd (E : Set Ω) : (P.prod P).real {w | w.2 ∈ E} = P.real E := by
  have he : {w : Ω × Ω | w.2 ∈ E} = Set.univ ×ˢ E := by ext; simp
  rw [he]
  simp [Measure.real, Measure.prod_prod]

lemma bad_prob (hn : Clocks P N) (hab : panel e 1 s a b) (hs : 0 < s) :
    P.real {ω | ¬ BarrierLink v r a b A B J (N ω)} =
      (P.prod P).real {w | ¬ JoinedIn v (-((e:ℝ)+s)) s r A B J (copies N w)} := by
  rw [← lift_snd]
  apply measureReal_congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (on_panel (v := v) (r := r) (A := A) (B := B) (J := J) hn hab hs)] with w he
  have hxy : (axis (N w.2)).2 = (copies N w).2 := rfl
  exact not_congr (he.trans (same_link hxy (by linarith [NNReal.coe_nonneg e])))

end TetrominoDeposition.Sh.Upright.Repetition
