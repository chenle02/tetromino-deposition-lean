/-
Le Chen. L:jar-cut for each of the 40 marked pieces. Book, Chapter 13. The order of the wins is the
comparison E:jar-reversal with L:jar-reward. It gives the winners on the two sides of the threshold.
The whole footprint then takes one colour, with at most the two adjoining sites, so one cut remains.
Targets: `CutOrder`, `CutChoice`, `CutColours`, `JarCut`.
-/
module

public import TetrominoDeposition.EveryJar.CutTarget
public import TetrominoDeposition.EveryJar.Reward

@[expose] public section

namespace TetrominoDeposition.EveryJar

open Graphical Landing

variable {g : Mark} {P : JarBoard} {k a : ℤ}

lemma mem_jar {j : ℤ} : j ∈ footprint g ↔ 0 ≤ j ∧ j ≤ (width g : ℤ) - 1 := by
  rw [(jar_offsets g).2.2.1, Finset.mem_Icc]

lemma jar_readers {c : ℤ} (h : c ∈ readers g) : -1 ≤ c ∧ c ≤ (width g : ℤ) := by
  obtain ⟨-, -, -, hs, he, -⟩ := jar_offsets g
  rcases hb : g.2 with _ | _
  · rw [hs hb, Finset.mem_Icc] at h
    omega
  · rw [(he hb).1, Finset.mem_Icc] at h
    exact h

lemma le_jarBest {J : Finset ℤ} {j : ℤ} (h : j ∈ J) :
    P (a + j) + (jarPeak g j : WithBot ℤ) ≤ jarBest g P a J :=
  Finset.le_sup (f := fun j => P (a + j) + (jarPeak g j : WithBot ℤ)) h

lemma jarBest_attained {J : Finset ℤ} (h : jarBest g P a J ≠ ⊥) :
    ∃ j ∈ J, P (a + j) + (jarPeak g j : WithBot ℤ) = jarBest g P a J := by
  have hJ : J.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact h Finset.sup_empty
  obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_sup J hJ
    fun j => P (a + j) + (jarPeak g j : WithBot ℤ)
  exact ⟨j, hj, e.symm⟩

/-- E:jar-reversal cannot hold: the two differences of tops add to at most one. -/
lemma peak_reversal (g : Mark) {d p q : ℤ} (hd : 1 ≤ d) (hp : d ≤ p) (hq : p < q)
    (hw : q ≤ (width g : ℤ) - 1) :
    jarPeak g q - jarPeak g p + jarPeak g (p - d) - jarPeak g (q - d) ≤ 1 := by
  have h4 := (jar_offsets g).2.1
  obtain ⟨-, -, h3, hc⟩ := jar_reward g
  rcases (by omega : width g = 3 ∨ width g = 4) with h | h
  · obtain ⟨rfl, rfl, rfl⟩ : d = 1 ∧ p = 1 ∧ q = 2 := by omega
    have := h3 h
    norm_num
    omega
  · have h1 := hc h q (mem_jar.2 (by omega)) p (mem_jar.2 (by omega))
    have h2 := hc h (p - d) (mem_jar.2 (by omega)) (q - d) (mem_jar.2 (by omega))
    omega

theorem jar_cut_order : CutOrder := by
  intro g P k a a' haa h h'
  obtain ⟨j, hj, ej⟩ := jarBest_attained (ne_bot_of_gt h)
  obtain ⟨i, hi, ei⟩ := jarBest_attained (ne_bot_of_gt h')
  rw [Finset.mem_filter, mem_jar] at hi hj
  have h1 : P (a' + i) + (jarPeak g (a' + i - a) : WithBot ℤ) ≤ jarLeft g P k a := by
    have := le_jarBest (g := g) (P := P) (a := a) (j := a' + i - a)
      (Finset.mem_filter.2 ⟨mem_jar.2 (by omega), by omega⟩ :
        _ ∈ (footprint g).filter fun j => a + j ≤ k)
    rwa [add_sub_cancel] at this
  have h2 : P (a + j) + (jarPeak g (a + j - a') : WithBot ℤ) ≤ jarRight g P k a' := by
    have := le_jarBest (g := g) (P := P) (a := a') (j := a + j - a')
      (Finset.mem_filter.2 ⟨mem_jar.2 (by omega), by omega⟩ :
        _ ∈ (footprint g).filter fun j => k < a' + j)
    rwa [add_sub_cancel] at this
  have h3 := (h1.trans_lt h).trans_eq ej.symm
  have h4 := (h2.trans_lt h').trans_eq ei.symm
  have hr := peak_reversal g (d := a' - a) (p := a' + i - a) (q := j)
    (by omega) (by omega) (by omega) (by omega)
  rw [show a' + i - a - (a' - a) = i by ring, show j - (a' - a) = a + j - a' by ring] at hr
  generalize P (a' + i) = u at h3 h4
  generalize P (a + j) = v at h3 h4
  induction u using WithBot.recBotCoe with
  | bot => simp at h4
  | coe u =>
    induction v using WithBot.recBotCoe with
    | bot => simp at h3
    | coe v =>
      norm_cast at h3 h4
      omega

lemma jarThreshold_le : jarThreshold g P k ≤ k + 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

/-- The threshold is k+1, or a straddling anchor with a strict right win. -/
lemma jarThreshold_cases : jarThreshold g P k = k + 1 ∨
    (k - (width g : ℤ) + 2 ≤ jarThreshold g P k ∧ jarThreshold g P k ≤ k) ∧
      jarLeft g P k (jarThreshold g P k) < jarRight g P k (jarThreshold g P k) := by
  have h := Finset.min'_mem (insert (k + 1) ((Finset.Icc (k - (width g : ℤ) + 2) k).filter
    fun a => jarLeft g P k a < jarRight g P k a)) (Finset.insert_nonempty _ _)
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at h
  exact h

/-- No strict right win before the threshold. -/
lemma right_le_left (h : a < jarThreshold g P k) : jarRight g P k a ≤ jarLeft g P k a := by
  by_contra hn
  have hr := jarThreshold_le (g := g) (P := P) (k := k)
  obtain ⟨j, hj, -⟩ := jarBest_attained (ne_bot_of_gt (not_le.1 hn))
  rw [Finset.mem_filter, mem_jar] at hj
  have hm : a ∈ (Finset.Icc (k - (width g : ℤ) + 2) k).filter
      fun a => jarLeft g P k a < jarRight g P k a := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, not_le.1 hn⟩
  have hle : jarThreshold g P k ≤ a := by
    unfold jarThreshold
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem hm)
  omega

/-- No strict left win from the threshold on. -/
lemma left_le_right (h : jarThreshold g P k ≤ a) : jarLeft g P k a ≤ jarRight g P k a := by
  by_contra hn
  rcases jarThreshold_cases (g := g) (P := P) (k := k) with e | ⟨-, hs⟩
  · obtain ⟨j, hj, -⟩ := jarBest_attained (ne_bot_of_gt (not_le.1 hn))
    rw [Finset.mem_filter, mem_jar] at hj
    omega
  · rcases h.eq_or_lt with e | hlt
    · rw [e] at hs
      exact hn hs.le
    · exact jar_cut_order g P k _ a hlt hs (not_le.1 hn)

lemma jarDepart_eq_max : jarDepart g P a = max (jarLeft g P k a) (jarRight g P k a) := by
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    by_cases h : a + j ≤ k
    · exact le_max_of_le_left (le_jarBest (Finset.mem_filter.2 ⟨hj, h⟩))
    · exact le_max_of_le_right (le_jarBest (Finset.mem_filter.2 ⟨hj, not_le.1 h⟩))
  · exact max_le (Finset.sup_mono (Finset.filter_subset _ _))
      (Finset.sup_mono (Finset.filter_subset _ _))

theorem jar_cut_choice : CutChoice := by
  intro g k
  have hw := (jar_offsets g).1
  refine ⟨fun P => ⟨?_, jarThreshold_le⟩, fun P P' h => ?_,
    fun P a hd => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases jarThreshold_cases (g := g) (P := P) (k := k) with e | ⟨h, -⟩ <;> omega
  · have key : ∀ a ∈ Finset.Icc (k - (width g : ℤ) + 2) k, ∀ J ⊆ footprint g,
        jarBest g P a J = jarBest g P' a J := by
      intro a ha J hJ
      refine Finset.sup_congr rfl fun j hj => ?_
      have hj' := mem_jar.1 (hJ hj)
      rw [Finset.mem_Icc] at ha
      rw [h (a + j) (Finset.mem_Icc.2 (by omega))]
    have e : (Finset.Icc (k - (width g : ℤ) + 2) k).filter
          (fun a => jarLeft g P k a < jarRight g P k a) =
        (Finset.Icc (k - (width g : ℤ) + 2) k).filter
          fun a => jarLeft g P' k a < jarRight g P' k a := by
      refine Finset.filter_congr fun a ha => ?_
      rw [jarLeft, jarRight, key a ha _ (Finset.filter_subset _ _),
        key a ha _ (Finset.filter_subset _ _), jarLeft, jarRight]
    simp only [jarThreshold, e]
  · have e : jarDepart g P a = jarLeft g P k a := by
      rw [jarDepart_eq_max (k := k), max_eq_left (right_le_left h)]
    rw [e] at hd ⊢
    obtain ⟨j, hj, ej⟩ := jarBest_attained hd
    rw [Finset.mem_filter] at hj
    exact ⟨j, hj.1, hj.2, ej⟩
  · have e : jarDepart g P a = jarRight g P k a := by
      rw [jarDepart_eq_max (k := k), max_eq_right (left_le_right h)]
    rw [e] at hd ⊢
    obtain ⟨j, hj, ej⟩ := jarBest_attained hd
    rw [Finset.mem_filter] at hj
    exact ⟨j, hj.1, hj.2, ej⟩

/-- An accepting site is in the footprint or adjoins it. -/
lemma accepts_range {y : ℤ} (h : JarAccepts g P a y) :
    y - a ∈ readers g ∧ a - 1 ≤ y ∧ y ≤ a + (width g : ℤ) := by
  have hr : y - a ∈ readers g := by
    by_contra hn
    exact h.1 (ite_eq_right hn)
  have := jar_readers hr
  exact ⟨hr, by omega, by omega⟩

/-- With a finite departure score every covered site accepts. -/
lemma covered_accepts {y : ℤ} (hd : jarDepart g P a ≠ ⊥) (hy : y - a ∈ footprint g) :
    JarAccepts g P a y := by
  obtain ⟨hr, hw⟩ := (jar_reward g).1 _ hy _ hy (by simp)
  have hle : P y + (jarPeak g (y - a) : WithBot ℤ) ≤ jarDepart g P a := by
    have := le_jarBest (g := g) (P := P) (a := a) hy
    rwa [add_sub_cancel] at this
  have hp : weight g (y - a) (y - a) = 1 + jarPeak g (y - a) - cost g (y - a) := rfl
  rw [JarAccepts, jarOffer, ite_eq_left hr]
  generalize jarDepart g P a = m at hd hle
  generalize P y = u at hle
  induction m using WithBot.recBotCoe with
  | bot => exact absurd rfl hd
  | coe m =>
    refine ⟨by rw [← WithBot.coe_add]; exact WithBot.coe_ne_bot, ?_⟩
    induction u using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe u =>
      rw [← WithBot.coe_add, WithBot.coe_le_coe] at hle ⊢
      omega

/-- One step from a winner reaches an accepting site with the offered score. -/
lemma step_of_winner {A : ℤ → ℤ → Prop} {j y v : ℤ} (hj : j ∈ footprint g)
    (hy : y - a ∈ readers g) (hA : ∀ u : ℤ, P (a + j) = (u : WithBot ℤ) → A (a + j) u)
    (ej : P (a + j) + (jarPeak g j : WithBot ℤ) = jarDepart g P a)
    (hv : jarOffer g P a y = (v : WithBot ℤ)) : JarStep g a A y v := by
  rw [jarOffer, ite_eq_left hy, ← ej] at hv
  generalize hu : P (a + j) = u at hv hA
  induction u using WithBot.recBotCoe with
  | bot => simp at hv
  | coe u =>
    refine Or.inr ⟨a + j, u, hA u rfl, by rwa [add_sub_cancel_left], hy, ?_⟩
    have hp : weight g j (y - a) = 1 + jarPeak g j - cost g (y - a) := rfl
    rw [add_sub_cancel_left, hp]
    rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj] at hv
    omega

theorem jar_cut_colours : CutColours := by
  intro g P k a L R hA
  have hw := (jar_offsets g).1
  by_cases hd : jarDepart g P a = ⊥
  · -- The letter is ignored.
    have ho : ∀ y, jarOffer g P a y = ⊥ := by
      intro y
      rw [jarOffer, hd, WithBot.bot_add, ite_self]
    have hn : ∀ y, ¬JarAccepts g P a y := fun y h => h.1 (ho y)
    have hl : ∀ y, JarLeftAfter g P k a y ↔ y ≤ k := by
      intro y
      simp [JarLeftAfter, hn y]
    refine ⟨⟨k, hl⟩, fun y v hv => ?_⟩
    have hv' : P y = (v : WithBot ℤ) := by
      rw [← hv, jarSpread, ho y, max_bot_right]
    have hy : y - a ∉ footprint g := by
      intro hy
      have := le_jarBest (g := g) (P := P) (a := a) hy
      rw [add_sub_cancel, hv', ← WithBot.coe_add] at this
      exact WithBot.coe_ne_bot (le_bot_iff.1 (this.trans_eq hd))
    rw [hl y]
    exact ⟨fun h => Or.inl ⟨hy, (hA y v hv').1 h⟩, fun h => Or.inl ⟨hy, (hA y v hv').2 h⟩⟩
  obtain ⟨hL, hR⟩ := (jar_cut_choice g k).2.2 P a hd
  have hc : ∀ y, a ≤ y → y ≤ a + (width g : ℤ) - 1 → JarAccepts g P a y :=
    fun y h1 h2 => covered_accepts hd (mem_jar.2 (by omega))
  refine ⟨?_, fun y v hv => ?_⟩
  · rcases lt_or_ge a (jarThreshold g P k) with h | h
    · obtain ⟨j, hj, hjk, -⟩ := hL h
      rw [mem_jar] at hj
      have hl : ∀ y, JarLeftAfter g P k a y ↔ JarAccepts g P a y ∨ y ≤ k := by
        intro y
        by_cases hy : JarAccepts g P a y <;> simp [JarLeftAfter, hy, h]
      by_cases he : JarAccepts g P a (a + width g)
      · refine ⟨max k (a + width g), fun y => ?_⟩
        rw [hl, le_max_iff]
        refine ⟨fun hy => hy.elim (fun hy => Or.inr (accepts_range hy).2.2) Or.inl, fun hy => ?_⟩
        by_cases hk : y ≤ k
        · exact Or.inr hk
        rcases (by omega : y = a + width g ∨ y ≤ a + (width g : ℤ) - 1) with rfl | h2
        · exact Or.inl he
        · exact Or.inl (hc y (by omega) h2)
      · refine ⟨max k (a + width g - 1), fun y => ?_⟩
        rw [hl, le_max_iff]
        refine ⟨fun hy => hy.elim (fun hy => Or.inr ?_) Or.inl, fun hy => ?_⟩
        · have h1 := (accepts_range hy).2.2
          have h2 : y ≠ a + width g := by rintro rfl; exact he hy
          omega
        · by_cases hk : y ≤ k
          · exact Or.inr hk
          · exact Or.inl (hc y (by omega) (by omega))
    · obtain ⟨j, hj, hjk, -⟩ := hR h
      rw [mem_jar] at hj
      have hl : ∀ y, JarLeftAfter g P k a y ↔ ¬JarAccepts g P a y ∧ y ≤ k := by
        intro y
        simp [JarLeftAfter, not_lt.2 h]
      by_cases he : JarAccepts g P a (a - 1)
      · refine ⟨min k (a - 2), fun y => ?_⟩
        rw [hl, le_min_iff]
        refine ⟨fun hy => ⟨hy.2, ?_⟩, fun hy => ⟨fun h1 => ?_, hy.1⟩⟩
        · by_contra h2
          rcases (by omega : y = a - 1 ∨ a ≤ y) with rfl | h3
          · exact hy.1 he
          · exact hy.1 (hc y h3 (by omega))
        · have := (accepts_range h1).2.1
          omega
      · refine ⟨min k (a - 1), fun y => ?_⟩
        rw [hl, le_min_iff]
        refine ⟨fun hy => ⟨hy.2, ?_⟩, fun hy => ⟨fun h1 => ?_, hy.1⟩⟩
        · by_contra h2
          exact hy.1 (hc y (by omega) (by omega))
        · have h3 := (accepts_range h1).2.1
          obtain rfl : y = a - 1 := by omega
          exact he h1
  · by_cases hy : JarAccepts g P a y
    · have hr := (accepts_range hy).1
      have hv' : jarOffer g P a y = (v : WithBot ℤ) := by
        rw [← hv, jarSpread, max_eq_right hy.2]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have ha : a < jarThreshold g P k := h.elim (·.2) fun h => absurd hy h.1
        obtain ⟨j, hj, hjk, ej⟩ := hL ha
        exact step_of_winner hj hr (fun u hu => (hA _ u hu).1 hjk) ej hv'
      · have ha : jarThreshold g P k ≤ a := not_lt.1 fun ha => h (Or.inl ⟨hy, ha⟩)
        obtain ⟨j, hj, hjk, ej⟩ := hR ha
        exact step_of_winner hj hr (fun u hu => (hA _ u hu).2 (not_le.2 hjk)) ej hv'
    · have hv' : P y = (v : WithBot ℤ) := by
        rw [← hv, jarSpread, max_eq_left]
        by_contra hn
        exact hy ⟨ne_bot_of_gt (not_le.1 hn), (not_le.1 hn).le⟩
      have hf : y - a ∉ footprint g := fun hf => hy (covered_accepts hd hf)
      refine ⟨fun h => Or.inl ⟨hf, (hA y v hv').1 (h.elim (fun h => absurd h.1 hy) (·.2))⟩,
        fun h => Or.inl ⟨hf, (hA y v hv').2 fun hk => h (Or.inr ⟨hy, hk⟩)⟩⟩

theorem jar_cut : JarCut := ⟨jar_cut_order, jar_cut_choice, jar_cut_colours⟩

end TetrominoDeposition.EveryJar
