/-
Le Chen. T:line-variance (c), L:jar-time.
Compare the countable codes with Route and check the event on all records.
-/
module

public import TetrominoDeposition.EveryJar.FrequentTimeTarget
public import TetrominoDeposition.Graphical.Catalogue

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set

namespace TetrominoDeposition.EveryJar

open Graphical

variable {n : Counts} {b : Marks} {t : Time} {w : Set Time} {y : ℤ}

private lemma path_of_route (hn : regular n) {cs : List ℤ} {x z : ℤ}
    (hr : Route n b 0 y w cs x z) (hw : ∀ v ∈ w, v ≤ t) :
    ∃ l, jarPath n b t y w l ∧ l.map Prod.snd = cs := by
  induction hr with
  | stop h =>
    refine ⟨[], ?_, rfl⟩
    rw [jarPath]
    exact fun _ hv => h _ hv.2.1 (visible_cover hn hv)
  | @step y w u a g c rest x z hu ha hj hl hc _ ih =>
    obtain ⟨p, hp, he, he₁, he₂⟩ := latest_unique hn hw hu ha hj hl
    obtain ⟨l, hpath, hcs⟩ := ih (fun _ hv => hv.2.le.trans (hw _ hu))
    refine ⟨(p,c) :: l, ?_, by simp [hcs]⟩
    rw [jarPath]
    exact ⟨hp.1, he₂.symm ▸ hc, by rw [he₁, he]; exact hpath⟩

private lemma route_of_path (hn : regular n) {l : List (Key × ℤ)}
    (hp : jarPath n b t y w l) (hw : ∀ v ∈ w, v ≤ t) :
    ∃ x z, Route n b 0 y w (l.map Prod.snd) x z := by
  induction l generalizing y w with
  | nil =>
    rw [jarPath] at hp
    refine ⟨_, _, .stop ?_⟩
    rintro u hu ⟨a, g, ha, hj⟩
    obtain ⟨p, hv, _⟩ := visible_index hn hw hu ha hj
    exact hp p hv
  | cons pc l ih =>
    obtain ⟨p, c⟩ := pc
    rw [jarPath] at hp
    obtain ⟨hl, hc, hpath⟩ := hp
    obtain ⟨x, z, hr⟩ := ih hpath (fun _ hv => hv.2.le.trans (hw _ hl.1.2.1))
    refine ⟨x, _, .step hl.1.2.1 (stamp_spec hn hl.1.1 b) hl.1.2.2 ?_ hc hr⟩
    rintro v hv ⟨a, g, ha, hj⟩
    obtain ⟨q, hq, he, _⟩ := visible_index hn hw hv ha hj
    exact he ▸ hl.2 _ hq

theorem jarPathCodes : JarPathCodes := by
  constructor
  · intro g
    have h : readers g ⊆ Finset.Icc (-1 : ℤ) 4 := fun _ hc => readers_range hc
    exact (Finset.card_le_card h).trans (by decide)
  intro n hn b t y cs
  constructor
  · rintro ⟨x, z, hr⟩
    exact path_of_route hn hr (fun _ hv => hv.2)
  · rintro ⟨l, hp, rfl⟩
    exact route_of_path hn hp (fun _ hv => hv.2)

variable {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Counts} {B : Ω → Marks}

lemma jarPath_measurable (hn : Measurable N) (hb : Measurable B) (t : Time)
    (l : List (Key × ℤ)) (y : ℤ) (W : Ω → Set Time)
    (hw : ∀ p, MeasurableSet {ω | stamp (N ω) t p ∈ W ω}) :
    MeasurableSet {ω | jarPath (N ω) (B ω) t y (W ω) l} := by
  induction l generalizing y W with
  | nil =>
    simp only [jarPath]
    exact test_forall fun p => (visible_measurable hn hb hw y p).compl
  | cons pc l ih =>
    obtain ⟨p, c⟩ := pc
    simp only [jarPath]
    have hr : MeasurableSet {g : Mark | c ∈ readers g} := (to_countable _).measurableSet
    have hr' : MeasurableSet {ω | c ∈ readers (B ω p)} := hb.eval hr
    refine (latest_measurable hn hb hw y p).inter (hr'.inter
      (ih (p.1 + c) (fun ω => Ioo 0 (stamp (N ω) t p)) ?_))
    exact fun q => (measurableSet_lt measurable_const (stamp_measurable hn t q)).inter
      (measurableSet_lt (stamp_measurable hn t q) (stamp_measurable hn t p))

lemma frequentTime_measurable (μ : Measure Mark) (hn : Measurable N) (hb : Measurable B)
    (t : Time) (l : List (Key × ℤ)) :
    Measurable fun ω => frequentTime μ (N ω) (B ω) t l := by
  have hh (r : List (Key × ℤ)) : Measurable fun ω => (jarHeadTime (N ω) t r : ℝ) := by
    rcases r with _ | ⟨⟨p, c⟩, r⟩
    · exact measurable_const
    · exact (stamp_measurable hn t p).coe_nnreal_real
  induction l with
  | nil => exact measurable_const
  | cons pc l ih =>
    obtain ⟨p, c⟩ := pc
    simp only [frequentTime]
    have hf : MeasurableSet {g : Mark | 1 / 8192 ≤ μ.real {g}} :=
      (to_countable _).measurableSet
    exact (Measurable.ite (hb.eval hf)
      ((stamp_measurable hn t p).coe_nnreal_real.sub (hh l)) measurable_const).add ih

theorem shortFrequentTime_measurable (μ : Measure Mark) (hn : Measurable N)
    (hb : Measurable B) (t : Time) (y : ℤ) :
    MeasurableSet (shortFrequentTime μ N B t y) :=
  test_exists fun l =>
    (jarPath_measurable hn hb t l y (fun _ => Ioc 0 t)
      (fun p => stamp_measurable hn t p measurableSet_Ioc)).inter
    (measurableSet_lt (frequentTime_measurable μ hn hb t l) measurable_const)

end TetrominoDeposition.EveryJar
