/-
Le Chen. Proof of `StickyBridge`, step 2, on fixed clocks in physical time: a path of the
marked line and a path of the E clocks alone pass through the same sites. The S marks met by
the first are the noise collected by the second.
-/
module

public import TetrominoDeposition.Mix.BridgeTarget
public import TetrominoDeposition.Cell.ColourJumps
public import TetrominoDeposition.Cell.SiteMarks
public import TetrominoDeposition.Cell.Rule

@[expose] public section
noncomputable section

open Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Bridge

open Graphical Cell

variable {n m E : Counts} {b : Bits} {w : Noise} {r d κ : ℝ} {a s t u v : Time} {e : Bool}
  {x y : ℤ} {c : List ℤ} {q : ℝ}

/-- The noise of the S marks in physical time. -/
def plain (d κ : ℝ) (n : Counts) (b : Bits) : Noise :=
  fun i t => d * stream false n b i t - κ * t

/-- The count at the upper end of a window. -/
def seen (e : Bool) (f : Time → ℕ) (t : Time) : ℕ := if e then f t else leftLim f t

lemma mem_window : v ∈ window e a t ↔ a < v ∧ v ≤ t ∧ (e = false → v < t) := by
  cases e
  · simp only [window, Bool.false_eq_true, ite_false, mem_Ioo, forall_const]
    exact ⟨fun h => ⟨h.1,h.2.le,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  · simp [window]

/-- Without a ring the count does not move. -/
lemma count_same (hm : regular m) (hst : s ≤ t) (h : ∀ v ∈ Ioc s t, ¬ ring m x v) :
    m x t = m x s := by
  refine le_antisymm (le_of_not_gt fun hlt => ?_) ((hm x).2.1 hst)
  exact h _ ⟨before_arrival hm hlt le_rfl,arrival_horizon _ _ _ _⟩ (arrival_spec hm hlt).1

lemma seen_same (hm : regular m) (hat : a ≤ t) (he : e = false → a < t)
    (h : ∀ v ∈ window e a t, ¬ ring m x v) : seen e (m x) t = m x a := by
  cases e with
  | true => exact count_same hm hat fun v hv => h v (mem_window.mpr ⟨hv.1,hv.2,by simp⟩)
  | false =>
    have hat := he rfl
    obtain ⟨p,hp,hq⟩ := left_near (hm x).2.1 (bot_le.trans_lt hat)
    change leftLim (m x) t = _
    rw [← hq (max p a) (le_max_left _ _) (max_lt hp hat)]
    refine count_same hm (le_max_right _ _) fun v hv => h v (mem_window.mpr ?_)
    have := hv.2.trans_lt (max_lt hp hat)
    exact ⟨hv.1,this.le,fun _ => this⟩

lemma seen_last (hm : regular m) (hu : u ∈ window e a t)
    (h : ∀ v ∈ window e a t, ring m x v → v ≤ u) : seen e (m x) t = m x u := by
  obtain ⟨h1,h2,h3⟩ := mem_window.mp hu
  refine seen_same hm h2 h3 fun v hv hr => ?_
  obtain ⟨k1,k2,k3⟩ := mem_window.mp hv
  exact k1.not_ge (h v (mem_window.mpr ⟨h1.trans k1,k2,k3⟩) hr)

lemma left_le_seen (hm : regular m) (hu : u ∈ window e a t) (hr : ring m x u) :
    leftLim (m x) u < seen e (m x) t := by
  obtain ⟨h1,h2,h3⟩ := mem_window.mp hu
  refine hr.2.trans_le ?_
  cases e with
  | true => exact (hm x).2.1 h2
  | false => exact (hm x).2.1.le_leftLim (h3 rfl)

lemma top_plain (hn : regular n) (e : Bool) (t : Time) (x : ℤ) :
    topValue e (plain d κ n b x) t = d * seen e (stream false n b x) t - κ * t := by
  cases e with
  | true => rfl
  | false =>
    change leftLim _ t = d * (leftLim _ t : ℕ) - κ * t
    have hm := (((decomposition n hn b).2 false).1 x).2.1
    rcases eq_zero_or_pos t with rfl | ht
    · rw [leftLim_eq_of_isBot fun _ => zero_le, leftLim_eq_of_isBot fun _ => zero_le]
      rfl
    · have := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
      refine leftLim_eq_of_tendsto (Tendsto.sub (Tendsto.const_mul _ ?_) (Tendsto.const_mul _ ?_))
      · exact ((continuous_of_discreteTopology (f := fun k : ℕ => (k:ℝ))).tendsto _).comp
          (hm.tendsto_leftLim t)
      · exact (NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds

/-- A path may be prolonged at its site over a stretch without E marks. -/
lemma lift (hu : u ∈ window e a t) (hq : ∀ v ∈ window e a t, ring E y v → v < u)
    (h : NoiseRoute r E w a false u y c x q) :
    NoiseRoute r E w a e t y c x (topValue e (w y) t - leftLim (w y) u + q) := by
  obtain ⟨h1,h2,h3⟩ := mem_window.mp hu
  have hin {v} (hv : v ∈ window e a t) (hr : ring E y v) : v ∈ window false a u := by
    have := hq v hv hr
    exact mem_window.mpr ⟨(mem_window.mp hv).1,this.le,fun _ => this⟩
  cases h with
  | stop no =>
    have := NoiseRoute.stop (r := r) (w := w) fun v hv hr => no v (hin hv hr) hr
    convert this using 1
    simp [topValue]
  | @step _ _ _ v c rest _ q hv hit last hc tail =>
    obtain ⟨k1,k2,k3⟩ := mem_window.mp hv
    have hv' : v ∈ window e a t :=
      mem_window.mpr ⟨k1,k2.trans h2,fun _ => (k3 rfl).trans_le h2⟩
    have := NoiseRoute.step hv' hit (fun z hz hr => last z (hin hz hr) hr) hc tail
    convert this using 1
    simp only [topValue, Bool.false_eq_true, ite_false]
    ring

/-- The same stretch may be cut off. -/
lemma lower (hu : u ∈ window e a t) (hq : ∀ v ∈ window e a t, ring E y v → v < u)
    (h : NoiseRoute r E w a e t y c x q) :
    NoiseRoute r E w a false u y c x (q - (topValue e (w y) t - leftLim (w y) u)) := by
  obtain ⟨h1,h2,h3⟩ := mem_window.mp hu
  have hout {v} (hv : v ∈ window false a u) : v ∈ window e a t := by
    obtain ⟨k1,k2,k3⟩ := mem_window.mp hv
    exact mem_window.mpr ⟨k1,k2.trans h2,fun _ => (k3 rfl).trans_le h2⟩
  cases h with
  | stop no =>
    have := NoiseRoute.stop (r := r) (w := w) fun v hv => no v (hout hv)
    convert this using 1
    simp [topValue]
  | @step _ _ _ v c rest _ q hv hit last hc tail =>
    have hv' : v ∈ window false a u := by
      have := hq v hv hit
      exact mem_window.mpr ⟨(mem_window.mp hv).1,this.le,fun _ => this⟩
    have := NoiseRoute.step hv' hit (fun z hz => last z (hout hz)) hc tail
    convert this using 1
    simp only [topValue, Bool.false_eq_true, ite_false]
    ring

lemma stream_iff (hn : regular n) (e : Bool) :
    ring (stream e n b) x u ↔ ring n x u ∧ b (x,leftLim (n x) u) = e :=
  ((decomposition n hn b).2 e).2 x u

/-- Over a stretch whose last S mark, if any, is at u only the drift is collected after u. -/
lemma top_after (hn : regular n) (hu : u ∈ window e a t)
    (h : ∀ v ∈ window e a t, ring n x v → v ≤ u) :
    topValue e (plain d κ n b x) t = plain d κ n b x u - κ * ((t:ℝ) - u) := by
  rw [top_plain hn, seen_last ((decomposition n hn b).2 false).1 hu
    fun v hv hr => h v hv ((stream_iff hn _).mp hr).1]
  unfold plain
  ring

lemma top_empty (hn : regular n) (hat : a ≤ t) (he : e = false → a < t)
    (h : ∀ v ∈ window e a t, ¬ ring n x v) :
    topValue e (plain d κ n b x) t = plain d κ n b x a - κ * ((t:ℝ) - a) := by
  rw [top_plain hn, seen_same ((decomposition n hn b).2 false).1 hat he
    fun v hv hr => h v hv ((stream_iff hn _).mp hr).1]
  unfold plain
  ring

/-- An S mark is worth d. -/
lemma plain_ring (hn : regular n) (h : ring (stream false n b) x u) :
    plain d κ n b x u - leftLim (plain d κ n b x) u = d := by
  have h1 := top_plain (d := d) (κ := κ) (b := b) hn false u x
  have h2 := (((decomposition n hn b).2 false).1 x).2.2.2.2 u h |>.1
  change leftLim _ u = d * (leftLim _ u : ℕ) - κ * u at h1
  rw [h1, plain, h2]
  push_cast
  ring

/-- From the marked line to the E clocks. -/
theorem to_noise (hn : regular n) {A : Set Time} {l : List ℤ} {z : ℤ}
    (h : Route n (marks b) a y A l x z) : ∀ e t, A = window e a t → a ≤ t →
      (e = false → a < t) → ∃ c, NoiseRoute d (stream true n b) (plain d κ n b) a e t y c x
        (d * z - κ * ((t:ℝ) - a)) := by
  induction h with
  | stop no =>
    rintro e t rfl hat he
    have no v hv hr := no v hv (cover_iff.mpr hr)
    refine ⟨[],?_⟩
    have := NoiseRoute.stop (r := d) (w := plain d κ n b)
      fun v hv hr => no v hv ((stream_iff (b := b) hn true).mp hr).1
    convert this using 1
    rw [top_empty hn hat he no]
    push_cast
    ring
  | @step y _ u i g c rest x z hu fire hit last read tail ih =>
    rintro e t rfl hat he
    obtain ⟨hr,rfl⟩ := fire
    have hi : y - i = 0 := by
      have := hit
      rw [marks, (cell_data _).1, Finset.mem_singleton] at this
      exact this
    obtain rfl : y = i := sub_eq_zero.mp hi
    have last v hv hr := last v hv (cover_iff.mpr hr)
    obtain ⟨h1,h2,h3⟩ := mem_window.mp hu
    obtain ⟨c',ih⟩ := ih false u (by simp [window]) h1.le fun _ => h1
    have hw := (cell_data (b (y,leftLim (n y) u))).2.2 c read
    rw [sub_self, show marks b (y,leftLim (n y) u) = cell (b (y,leftLim (n y) u)) from rfl, hw]
    rw [marks, (cell_data _).2.1] at read
    cases hb : b (y,leftLim (n y) u) with
    | true =>
      rw [hb] at read
      have hc : c = -1 ∨ c = 0 ∨ c = 1 := by simpa using read
      refine ⟨c :: c',?_⟩
      have := NoiseRoute.step hu ((stream_iff hn true).mpr ⟨hr,hb⟩)
        (fun v hv hr => last v hv ((stream_iff hn true).mp hr).1) hc ih
      convert this using 1
      rw [top_after hn hu last]
      split_ifs <;> push_cast <;> ring
    | false =>
      rw [hb] at read
      obtain rfl : c = 0 := by simpa using read
      rw [add_zero] at ih
      refine ⟨c',?_⟩
      have hq v (hv : v ∈ window e a t) (hr' : ring (stream true n b) y v) : v < u := by
        obtain ⟨k1,k2⟩ := (stream_iff hn true).mp hr'
        refine lt_of_le_of_ne (last v hv k1) ?_
        rintro rfl
        exact absurd (hb.symm.trans k2) (by simp)
      convert lift hu hq ih using 1
      rw [top_after hn hu last]
      have := plain_ring (d := d) (κ := κ) hn ((stream_iff hn false).mpr ⟨hr,hb⟩)
      push_cast
      linear_combination -this

/-- Induct on the number of E marks used, then on the marks left at the site. -/
lemma to_route_aux (k l : ℕ) {t : Time} {e : Bool} {x y : ℤ} {c : List ℤ} {q : ℝ} (hn : regular n)
    (hk : c.length = k) (hl : seen e (n y) t = l) (hat : a ≤ t) (he : e = false → a < t)
    (h : NoiseRoute d (stream true n b) (plain d κ n b) a e t y c x q) :
    ∃ l z, Route n (marks b) a y (window e a t) l x z ∧ q = d * z - κ * ((t:ℝ) - a) := by
  rcases last_or_none hn (marks b) y (w := window e a t) (t := t)
    (fun v hv => (mem_window.mp hv).2.1) with no | ⟨u,i,g,L⟩
  · have no' v hv hr := no v hv (cover_iff.mpr hr)
    cases h with
    | stop _ =>
      refine ⟨[],0,.stop no,?_⟩
      rw [top_empty hn hat he no']
      push_cast
      ring
    | step hu hit => exact absurd ((stream_iff hn true).mp hit).1 (no' _ hu)
  · obtain ⟨hu,⟨hr,rfl⟩,hit,last⟩ := L
    obtain rfl : y = i := by
      have := hit
      rw [marks, (cell_data _).1, Finset.mem_singleton] at this
      exact sub_eq_zero.mp this
    have last' v hv hr := last v hv (cover_iff.mpr hr)
    obtain ⟨h1,h2,h3⟩ := mem_window.mp hu
    cases hb : b (y,leftLim (n y) u) with
    | true =>
      have hr' := (stream_iff hn true).mpr ⟨hr,hb⟩
      cases h with
      | stop no => exact absurd hr' (no u hu)
      | @step _ _ _ v c rest _ q hv hit' lastv hc tail =>
        obtain rfl : u = v := (lastv u hu hr').antisymm (last' v hv ((stream_iff hn _).mp hit').1)
        obtain ⟨l,z,hl,hz⟩ := to_route_aux rest.length _ hn rfl rfl h1.le (fun _ => h1) tail
        have hread : c ∈ readers (marks b (y,leftLim (n y) u)) := by
          rw [marks, (cell_data _).2.1, hb]
          simpa using hc
        refine ⟨c :: l,_,.step hu ⟨hr,rfl⟩ hit last hread (by simpa [window] using hl),?_⟩
        have hw := (cell_data (b (y,leftLim (n y) u))).2.2 c hread
        rw [sub_self, show marks b (y,leftLim (n y) u) = cell (b (y,leftLim (n y) u)) from rfl,
          hw, top_after hn hu last', hz]
        split_ifs <;> push_cast <;> ring
    | false =>
      have hq v (hv : v ∈ window e a t) (hr' : ring (stream true n b) y v) : v < u := by
        obtain ⟨k1,k2⟩ := (stream_iff hn true).mp hr'
        refine lt_of_le_of_ne (last' v hv k1) ?_
        rintro rfl
        exact absurd (hb.symm.trans k2) (by simp)
      have hlt := left_le_seen hn hu hr
      obtain ⟨l,z,hl,hz⟩ := to_route_aux k _ hn hk rfl h1.le (fun _ => h1) (lower hu hq h)
      have hread : 0 ∈ readers (marks b (y,leftLim (n y) u)) := by
        rw [marks, (cell_data _).2.1, hb]
        simp
      refine ⟨0 :: l,_,.step hu ⟨hr,rfl⟩ hit last hread (by simpa [window] using hl),?_⟩
      have hw := (cell_data (b (y,leftLim (n y) u))).2.2 0 hread
      have hp := plain_ring (d := d) (κ := κ) hn ((stream_iff hn false).mpr ⟨hr,hb⟩)
      rw [top_after hn hu last'] at hz
      rw [sub_self, show marks b (y,leftLim (n y) u) = cell (b (y,leftLim (n y) u)) from rfl, hw]
      push_cast
      linear_combination hz + hp
termination_by (k,l)
decreasing_by
  all_goals first
    | exact Prod.Lex.right _ (hl ▸ hlt)
    | exact Prod.Lex.left _ _ (hk ▸ Nat.lt_succ_self _)

/-- From the E clocks back to the marked line: insert the stays at the S marks. -/
theorem to_route (hn : regular n) (hat : a ≤ t) (he : e = false → a < t)
    (h : NoiseRoute d (stream true n b) (plain d κ n b) a e t y c x q) :
    ∃ l z, Route n (marks b) a y (window e a t) l x z ∧ q = d * z - κ * ((t:ℝ) - a) :=
  to_route_aux _ _ hn rfl rfl hat he h

end TetrominoDeposition.Mix.Bridge
