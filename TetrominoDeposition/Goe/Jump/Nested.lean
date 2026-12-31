/-
Le Chen. The output of three independent steps is almost surely given by the rational sites.
Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.Jump.Supply

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal

namespace TetrominoDeposition.Goe.Jump

/-- A lower semicontinuous profile reaches its supremum on the rational sites. -/
lemma lsc_bdd {T : ℝ → ℝ} (hT : LowerSemicontinuous T) {b : ℝ} (h : ∀ q : ℚ, T q ≤ b) (x : ℝ) :
    T x ≤ b := by
  by_contra hx
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hT.isOpen_preimage b) ⟨x, not_le.1 hx⟩
  exact absurd (h q) (not_le.2 hq)

lemma lsc_rat {T : ℝ → ℝ} (hT : LowerSemicontinuous T) (bd : BddAbove (range fun q : ℚ => T q)) :
    ⨆ x : ℝ, T x = ⨆ q : ℚ, T q := by
  have h (x : ℝ) : T x ≤ ⨆ q : ℚ, T q := lsc_bdd hT (fun q => le_ciSup bd q) x
  exact le_antisymm (ciSup_le h) (ciSup_le fun q => le_ciSup (f := T) ⟨_, by
    rintro _ ⟨x, rfl⟩; exact h x⟩ q)

lemma full_lsc {k : ℝ → ℝ → ℝ} {R : ℝ → ℝ} (hk : Continuous (uncurry k))
    (bd : ∀ y, BddAbove (range fun x => R x + k x y)) : LowerSemicontinuous (fullOutput k R) :=
  lowerSemicontinuous_ciSup bd fun x => (continuous_const.add
    (hk.comp (by fun_prop : Continuous fun y : ℝ => (x, y)))).lowerSemicontinuous

lemma full_add {k : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {y : ℝ} (bd : BddAbove (range fun x => H x + k x y))
    (c : ℝ) : fullOutput k (fun x => H x + c) y = fullOutput k H y + c := by
  have m : (⨆ x, H x + k x y) + c = ⨆ x, (H x + k x y) + c :=
    (OrderIso.addRight c).map_ciSup bd
  rw [fullOutput, fullOutput, m]
  exact iSup_congr fun x => by ring

/-- The profile G with the kernel k is bounded above, uniformly on bounded sets of sites. -/
def Tame (k : Ker) (G : Path) : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ q ∈ rats (Icc (-(n : ℝ)) n), ∀ r : ℚ, G r + k r q ≤ N

lemma tame_meas {X : Type*} [MeasurableSpace X] {f : X → Ker} {g : X → Path} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {x | Tame (f x) (g x)} := by
  have : {x | Tame (f x) (g x)} = ⋂ n : ℕ, ⋃ N : ℕ, ⋂ q ∈ rats (Icc (-(n : ℝ)) n), ⋂ r : ℚ,
      {x | g x r + f x r q ≤ N} := by ext x; simp [Tame]
  rw [this]
  exact .iInter fun n => .iUnion fun N => .biInter (to_countable _) fun q _ => .iInter fun r =>
    measurableSet_le (((measurable_pi_apply r).comp hg).add
      ((measurable_pi_apply q).comp ((measurable_pi_apply r).comp hf))) measurable_const

lemma Tame.shift {k : Ker} {G : Path} (h : Tame k G) (c : ℝ) : Tame k fun q => G q + c := by
  intro n
  obtain ⟨N, hN⟩ := h n
  obtain ⟨N', h'⟩ := exists_nat_ge (N + c)
  exact ⟨N', fun q hq r => by linarith [hN q hq r]⟩

lemma Tame.bdd {k : ℝ → ℝ → ℝ} {R : ℝ → ℝ} (hk : Continuous (uncurry k)) (hR : Continuous R)
    (h : Tame (kerQ k) (pathQ R)) (y : ℝ) : BddAbove (range fun x => R x + k x y) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (|y| + 1)
  obtain ⟨N, hN⟩ := h n
  have hy := abs_le.1 (le_refl |y|)
  have c1 (x : ℝ) : Continuous fun y => R x + k x y :=
    continuous_const.add (hk.comp (by fun_prop : Continuous fun y : ℝ => (x, y)))
  have c2 (y : ℝ) : Continuous fun x => R x + k x y :=
    hR.add (hk.comp (by fun_prop : Continuous fun x : ℝ => (x, y)))
  have a1 (r : ℚ) : R r + k r y ≤ N := by
    by_contra hc
    have o : IsOpen ((fun y => R r + k r y) ⁻¹' Ioi (N : ℝ) ∩ Ioo (-(n : ℝ)) n) :=
      (isOpen_Ioi.preimage (c1 r)).inter isOpen_Ioo
    obtain ⟨q, h1, h2⟩ := Rat.denseRange_cast.exists_mem_open o
      ⟨y, not_le.1 hc, by linarith [hy.1], by linarith [hy.2]⟩
    exact absurd (hN q ⟨h2.1.le, h2.2.le⟩ r) (not_le.2 h1)
  refine ⟨N, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact lsc_bdd (c2 y).lowerSemicontinuous a1 x

lemma tame_of {k : ℝ → ℝ → ℝ} {R : ℝ → ℝ} (bd : ∀ y, BddAbove (range fun x => R x + k x y))
    (c : Continuous (fullOutput k R)) : Tame (kerQ k) (pathQ R) := by
  intro n
  obtain ⟨b, hb⟩ := ((isCompact_Icc (a := -(n : ℝ)) (b := n)).image c).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_ge b
  exact ⟨N, fun q hq r => (le_ciSup (bd q) (r : ℝ)).trans ((hb ⟨q, hq, rfl⟩).trans hN)⟩

/-- The three steps on the rational sites. -/
def last (k₁ k k₂ : Ker) (G : Path) : ℝ := act univ 0 k₁ (act univ 0 k (act univ 0 k₂ G)) 0

lemma nested_eq {k₁ k k₂ : ℝ → ℝ → ℝ} {H : ℝ → ℝ} (h₁ : Continuous (uncurry k₁))
    (h : Continuous (uncurry k)) (h₂ : Continuous (uncurry k₂)) (hH : Continuous H)
    (b₂ : ∀ y, BddAbove (range fun x => H x + k₂ x y)) (cR : Continuous (fullOutput k₂ H))
    (tm : Tame (kerQ k) (act univ 0 (kerQ k₂) (pathQ H)))
    (fin : BddAbove (range fun q : ℚ =>
      act univ 0 (kerQ k) (act univ 0 (kerQ k₂) (pathQ H)) q + kerQ k₁ q 0)) (ζ : ℝ) :
    fullOutput k₁ (fullOutput k (fullOutput k₂ fun y => H y + ζ)) 0 =
      last (kerQ k₁) (kerQ k) (kerQ k₂) (pathQ H) + ζ := by
  have rat {k : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {q : ℚ} (b : BddAbove (range fun x => H x + k x q)) :
      BddAbove (range fun r : ℚ => H r + k r q) := b.mono (by rintro _ ⟨r, rfl⟩; exact ⟨r, rfl⟩)
  have e₂ : act univ 0 (kerQ k₂) (pathQ H) = pathQ (fullOutput k₂ H) :=
    funext fun q => act_full h₂ hH (rat (b₂ q))
  rw [e₂] at tm fin
  have b := Tame.bdd h cR tm
  have e : act univ 0 (kerQ k) (pathQ (fullOutput k₂ H)) =
      pathQ (fullOutput k (fullOutput k₂ H)) := funext fun q => act_full h cR (rat (b q))
  rw [e] at fin
  set T := fullOutput k (fullOutput k₂ H) with hT
  have lT : LowerSemicontinuous fun x => T x + k₁ x 0 := (full_lsc h b).add
    (h₁.comp (by fun_prop : Continuous fun x : ℝ => (x, (0 : ℝ)))).lowerSemicontinuous
  have fin' : BddAbove (range fun q : ℚ => T q + k₁ q 0) := by
    refine fin.mono ?_
    rintro _ ⟨q, rfl⟩
    exact ⟨q, by simp [kerQ, pathQ]⟩
  have b₁ : BddAbove (range fun x => T x + k₁ x 0) := by
    obtain ⟨c, hc⟩ := fin'
    refine ⟨c, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact lsc_bdd lT (fun q => hc ⟨q, rfl⟩) x
  have s₂ : (fullOutput k₂ fun y => H y + ζ) = fun y => fullOutput k₂ H y + ζ :=
    funext fun y => full_add (b₂ y) ζ
  have s : (fullOutput k fun y => fullOutput k₂ H y + ζ) = fun y => T y + ζ :=
    funext fun y => full_add (b y) ζ
  rw [s₂, s, full_add b₁ ζ, last, e₂, e]
  congr 1
  rw [fullOutput, lsc_rat lT fin']
  have m : (⨆ q : ℚ, T q + k₁ q 0) + -T 0 = ⨆ q : ℚ, (T q + k₁ q 0) + -T 0 :=
    (OrderIso.addRight (-T 0)).map_ciSup fin'
  have m' : (⨆ q : (univ : Set ℚ), (pathQ T q - pathQ T 0 + kerQ k₁ q 0)) =
      ⨆ q : ℚ, (T q + k₁ q 0) + -T 0 := by
    rw [← (Equiv.Set.univ ℚ).iSup_comp]
    refine iSup_congr fun q => ?_
    simp only [pathQ, kerQ, Rat.cast_zero, Equiv.Set.univ_apply]
    ring
  rw [act, m', ← m]
  simp only [pathQ, Rat.cast_zero]
  ring

section Transfer

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {Q : Measure S}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {X : Type} [MeasurableSpace X]

/-- An event that does not see the constant has the same probability for the output. -/
theorem still_transfer (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {u : ℝ}
    (h0 : 0 < u) (h1 : u ≤ 1) (μ : Measure X) [IsProbabilityMeasure μ] {D : Set (X × Path)}
    (mD : MeasurableSet D) (inv : ∀ x G c, (x, G) ∈ D → (x, fun q => G q + c) ∈ D) :
    (μ.prod (P.prod Q)) {p | (p.1, act univ 0 (kerQ (K u p.2.1)) (pathQ (B p.2.2))) ∉ D} =
      (μ.prod Q) {p | (p.1, pathQ (B p.2)) ∉ D} := by
  have mK := ev.kernel.measurable u h0 h1
  have mB : Measurable fun σ => pathQ (B σ) := pathQ_meas.comp hB.measurable
  have mp := point_meas mK hB.measurable
  have mg : Measurable fun z : Ker × Path => pin 0 (act univ 0 z.1 z.2) := by fun_prop
  have iff (x : X) (G : Path) : (x, G) ∈ D ↔ (x, pin 0 G) ∈ D := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := inv x G (-G 0) h
      simp only [← sub_eq_add_neg] at this
      exact this
    · have := inv x _ (G 0) h
      simp only [pin, sub_add_cancel] at this
      exact this
  have l1 : (μ.prod (P.prod Q)).map (Prod.map id
      ((fun z : Ker × Path => pin 0 (act univ 0 z.1 z.2)) ∘ point K B u)) =
      μ.prod (pathLaw Q B) := by
    rw [← Measure.map_prod_map μ (P.prod Q) measurable_id (mg.comp mp), Measure.map_id]
    congr 1
    rw [← still_law hB ev h0 h1, ← point_law mK hB.measurable, Measure.map_map mg mp]
  have l2 : (μ.prod Q).map (Prod.map id fun σ => pathQ (B σ)) = μ.prod (pathLaw Q B) := by
    rw [← Measure.map_prod_map μ Q measurable_id mB, Measure.map_id]
    rfl
  have a1 : _ = _ := congrArg (fun ν : Measure (X × Path) => ν Dᶜ) (l1.trans l2.symm)
  beta_reduce at a1
  rw [Measure.map_apply (measurable_id.prodMap (mg.comp mp)) mD.compl,
    Measure.map_apply (measurable_id.prodMap mB) mD.compl] at a1
  refine Eq.trans (congrArg _ ?_) a1
  ext p
  exact not_congr (iff _ _)

lemma still_ae (hB : TwoSidedMotion Q B) (ev : ShortEvolution P K Q B) {u : ℝ}
    (h0 : 0 < u) (h1 : u ≤ 1) (μ : Measure X) [IsProbabilityMeasure μ] {D : Set (X × Path)}
    (mD : MeasurableSet D) (inv : ∀ x G c, (x, G) ∈ D → (x, fun q => G q + c) ∈ D)
    (h : ∀ᵐ p ∂μ.prod Q, (p.1, pathQ (B p.2)) ∈ D) :
    ∀ᵐ p ∂μ.prod (P.prod Q), (p.1, act univ 0 (kerQ (K u p.2.1)) (pathQ (B p.2.2))) ∈ D := by
  rw [ae_iff] at h ⊢
  rw [still_transfer hB ev h0 h1 μ mD inv, h]

end Transfer

section Three

variable {Ω₁ Ω₂ Ω S : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω]
  [MeasurableSpace S] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P : Measure Ω} {Q : Measure S}
  [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {K₁ : ℝ → Ω₁ → ℝ → ℝ → ℝ} {K₂ : ℝ → Ω₂ → ℝ → ℝ → ℝ}
  {K : ℝ → Ω → ℝ → ℝ → ℝ} {B : S → ℝ → ℝ}

/-- **The three steps.** -/
theorem nested_ae (hB : TwoSidedMotion Q B) (ev₁ : ShortEvolution P₁ K₁ Q B)
    (ev : ShortEvolution P K Q B) (ev₂ : ShortEvolution P₂ K₂ Q B) {τ h s : ℝ} (t0 : 0 < τ)
    (t1 : τ ≤ 1) (h0 : 0 < h) (h1 : h ≤ 1) (s0 : 0 < s) (s1 : s ≤ 1) :
    ∀ᵐ z : (Ω₁ × Ω) × (Ω₂ × S) ∂(P₁.prod P).prod (P₂.prod Q), ∀ ζ : ℝ,
      fullOutput (K₁ τ z.1.1) (fullOutput (K h z.1.2)
        (fullOutput (K₂ s z.2.1) fun y => B z.2.2 y + ζ)) 0 =
      last (kerQ (K₁ τ z.1.1)) (kerQ (K h z.1.2)) (kerQ (K₂ s z.2.1)) (pathQ (B z.2.2)) + ζ := by
  have m₁ : Measurable fun ω => kerQ (K₁ τ ω) := kerQ_meas.comp (ev₁.kernel.measurable τ t0 t1)
  have m : Measurable fun ω => kerQ (K h ω) := kerQ_meas.comp (ev.kernel.measurable h h0 h1)
  have a1 : ∀ᵐ p : Ω₂ × S ∂P₂.prod Q, (∀ y, BddAbove (range fun x => B p.2 x + K₂ s p.1 x y)) ∧
      Continuous (fullOutput (K₂ s p.1) (B p.2)) := by
    filter_upwards [ev₂.output s 0 s0 s1 (by simp)] with p hp
    simpa using hp
  have a2 : ∀ᵐ p : Ω × S ∂P.prod Q, Tame (kerQ (K h p.1)) (pathQ (B p.2)) := by
    filter_upwards [ev.output h 0 h0 h1 (by simp)] with p hp
    simp only [zero_mul, add_zero] at hp
    exact tame_of hp.1 hp.2
  have a2' : ∀ᵐ p : (Ω₁ × Ω) × S ∂(P₁.prod P).prod Q,
      (p.1, pathQ (B p.2)) ∈ {x : (Ω₁ × Ω) × Path | Tame (kerQ (K h x.1.2)) x.2} := by
    have q : QuasiMeasurePreserving (Prod.map (Prod.snd : Ω₁ × Ω → Ω) (id : S → S))
        ((P₁.prod P).prod Q) (P.prod Q) :=
      (measurePreserving_snd.prod (MeasurePreserving.id Q)).quasiMeasurePreserving
    exact q.ae a2
  have b2 := still_ae hB ev₂ s0 s1 (P₁.prod P) (tame_meas
    (m.comp (measurable_snd.comp measurable_fst)) measurable_snd)
    (fun x G c hG => Tame.shift hG c) a2'
  let D₁ : Set (Ω₁ × Path) := {x | BddAbove (range fun r : ℚ => x.2 r + kerQ (K₁ τ x.1) r 0)}
  have mD₁ : MeasurableSet D₁ := measurableSet_bddAbove_range fun r =>
    ((measurable_pi_apply r).comp measurable_snd).add
      ((measurable_pi_apply 0).comp ((measurable_pi_apply r).comp (m₁.comp measurable_fst)))
  have sh {k : Ker} {G : Path} (hG : BddAbove (range fun r : ℚ => G r + k r 0)) (c : ℝ) :
      BddAbove (range fun r : ℚ => (G r + c) + k r 0) := by
    obtain ⟨b, hb⟩ := hG
    refine ⟨b + c, ?_⟩
    rintro _ ⟨r, rfl⟩
    have : G r + k r 0 ≤ b := hb ⟨r, rfl⟩
    dsimp only
    linarith
  have a3 : ∀ᵐ p : Ω₁ × S ∂P₁.prod Q, (p.1, pathQ (B p.2)) ∈ D₁ := by
    filter_upwards [ev₁.output τ 0 t0 t1 (by simp)] with p hp
    refine (hp.1 0).mono ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨r, by simp [pathQ, kerQ]⟩
  have b3 := still_ae hB ev h0 h1 P₁ mD₁ (fun x G c hG => sh hG c) a3
  have mout : Measurable fun x : (Ω₁ × Ω) × Path => act univ 0 (kerQ (K h x.1.2)) x.2 :=
    act_comp (m.comp (measurable_snd.comp measurable_fst)) measurable_snd _ _
  have mD : MeasurableSet {x : (Ω₁ × Ω) × Path |
      (x.1.1, act univ 0 (kerQ (K h x.1.2)) x.2) ∈ D₁} :=
    ((measurable_fst.comp measurable_fst).prodMk mout) mD₁
  have b3' : ∀ᵐ p : (Ω₁ × Ω) × S ∂(P₁.prod P).prod Q, (p.1, pathQ (B p.2)) ∈
      {x : (Ω₁ × Ω) × Path | (x.1.1, act univ 0 (kerQ (K h x.1.2)) x.2) ∈ D₁} :=
    (measurePreserving_prodAssoc P₁ P Q).quasiMeasurePreserving.ae b3
  have c3 := still_ae hB ev₂ s0 s1 (P₁.prod P) mD (fun x G c hG => by
    change (x.1, act univ 0 _ fun q => G q + c) ∈ D₁
    rw [act_shift]
    exact sh hG c) b3'
  have a1' : ∀ᵐ z : (Ω₁ × Ω) × (Ω₂ × S) ∂(P₁.prod P).prod (P₂.prod Q),
      (∀ y, BddAbove (range fun x => B z.2.2 x + K₂ s z.2.1 x y)) ∧
        Continuous (fullOutput (K₂ s z.2.1) (B z.2.2)) :=
    Measure.quasiMeasurePreserving_snd.ae a1
  filter_upwards [a1', b2, c3] with z h1' h2' h3' ζ
  exact nested_eq (ev₁.kernel.continuous τ t0 t1 _) (ev.kernel.continuous h h0 h1 _)
    (ev₂.kernel.continuous s s0 s1 _) (hB.continuous _) h1'.1 h1'.2 h2' h3' ζ

end Three

end TetrominoDeposition.Goe.Jump
