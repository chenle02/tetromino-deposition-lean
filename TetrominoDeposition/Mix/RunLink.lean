/-
Le Chen. One step of the connection to a prescribed site, on the sticky clock. Book, Chapter
14, proof of L:power-prescribed, Steps 1 to 3. The tests are those of `Cell.LinkTests` to
`Cell.LinkExtension`, for the centred score. The last piece differs: after centring, a
connecting path can have a negative reward.
-/
module

public import TetrominoDeposition.Mix.ManySites
public import TetrominoDeposition.Ages.SlabLaw
public import TetrominoDeposition.Ages.KernelProof
public import TetrominoDeposition.Cell.LinkExtension

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Mix

open Ages Cell Cell.Chord Graphical

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S}
  {V e B D E M b γ θ ξ h l r c C : ℝ} {x y : ℤ}

/-- The physical level of a centred reward c over the duration l. -/
def rawLevel (X : Diagram S) (l c : ℝ) : ℝ := (c + X.drift*l)/X.d

lemma raw_mono (X : Diagram S) (l : ℝ) (hc : c ≤ C) : rawLevel X l c ≤ rawLevel X l C :=
  div_le_div_of_nonneg_right (by linarith) X.d_pos.le

/-- No path from x to y over the duration l is within C of the best value. -/
def runFailure (X : Diagram S) (V l : ℝ) (x y : ℤ) (C : ℝ) : Set S :=
  missedLink X.N X.B (X.physical l) x y
    (rawLevel X l (bestValue X.speed V l ((x:ℝ)-y) - C))

lemma unjoined_missed (X : Diagram S) (l : ℝ) (x y : ℤ) (c : ℝ) :
    unjoined X 0 l x y c =ᵐ[X.law] missedLink X.N X.B (X.physical l) x y (rawLevel X l c) := by
  have h := unjoined_physical X 0 l x y c
  have h0 : X.physical 0 = 0 := by simp [Diagram.physical]
  simp only [h0,joinFailure,zero_add] at h
  exact h

/-- One centred score test, with one bound for all durations, slopes and sites in range. -/
def RunTail (X : Diagram S) (V e B D : ℝ) : Prop :=
  ∀ s : ℝ, 1 ≤ s → s ≤ B → ∀ w : ℝ, |w| ≤ V+1 → ∀ y : ℤ,
    X.law.real {ω | e < |X.score 0 s w y ω - s*X.speed w|} ≤ D

def runBad (X : Diagram S) (u s : ℝ) (y : ℤ) (e : ℝ) (U : Finset ℝ) : Set S :=
  ⋃ w ∈ U, {ω | e < |X.score u s w y ω - s*X.speed w|}

lemma run_tests (hf : RunTail X V e B D) {s : ℝ} (hs : 1 ≤ s) (hB : s ≤ B) (u : ℝ) (y : ℤ)
    {U : Finset ℝ} (hu : ∀ w ∈ U, |w| ≤ V+1) :
    X.law.real (runBad X u s y e U) ≤ U.card*D := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun w hw => ?_
  have hm : MeasurableSet {z : ℝ | e < |z - s*X.speed w|} :=
    measurableSet_lt measurable_const
      (show Measurable (fun z : ℝ => |z - s*X.speed w|) by fun_prop)
  have hl := congrArg ENNReal.toReal
    (((X.score_law Speed.lineInput u s w y).trans
      (X.score_law Speed.lineInput 0 s w y).symm).measure_mem_eq hm)
  exact (le_of_eq hl).trans (hf s hs hB w (hu w hw) y)

lemma run_passed {ω : S} {u s w : ℝ} {U : Finset ℝ} (h : ω ∉ runBad X u s y e U) (hw : w ∈ U) :
    |X.score u s w y ω - s*X.speed w| ≤ e :=
  le_of_not_gt fun h' => h (mem_biUnion hw h')

lemma score_later (X : Diagram S) (u s w : ℝ) (y : ℤ) (ω : S) :
    X.score u s w y ω = X.d*laterValue (X.N ω) (marks (X.B ω)) (X.physical u) (X.physical s) y
      (w/X.d) - X.drift*s := rfl

/-- The site chosen by the slope p has a path that passes all the tests. -/
lemma run_winner (X : Diagram S) (u s : ℝ) (y : ℤ) (p : ℝ) (U : Finset ℝ) (e : ℝ) :
    let J := selectedSite X.N X.B (X.physical u) (X.physical s) y (p/X.d)
    ∀ᵐ ω ∂X.law, ω ∉ runBad X u s y e (insert p U) →
      ∃ k ∈ weightsAt (X.N ω) (marks (X.B ω)) (X.physical u) (X.physical u+X.physical s) (J ω) y,
        s*X.speed p-e ≤ (X.d*k-X.drift*s)+p*((J ω:ℝ)-y) ∧
        ∀ w ∈ U, (X.d*k-X.drift*s)+w*((J ω:ℝ)-y) ≤ s*X.speed w+e := by
  intro J
  filter_upwards [X.kernel_search] with ω hn hs
  have hd := X.d_pos
  obtain ⟨k,hk,hk',hw⟩ := chosen_weight hn.1 hn.2 (marks (X.B ω)) (X.physical u) (X.physical s)
    y (p/X.d)
  change (k:ℝ)+p/X.d*((J ω:ℝ)-y) = _ at hk'
  change ∀ w : ℝ, (k:ℝ)+w*((J ω:ℝ)-y) ≤ _ at hw
  have he (w : ℝ) : X.d*((k:ℝ)+w/X.d*((J ω:ℝ)-y)) = X.d*k+w*((J ω:ℝ)-y) := by
    field_simp
  refine ⟨k,hk,?_,fun w hw' => ?_⟩
  · have h := (abs_le.mp (run_passed hs (Finset.mem_insert_self _ _))).1
    rw [score_later,← hk',he] at h
    linarith only [h]
  have h := (abs_le.mp (run_passed hs (Finset.mem_insert_of_mem hw'))).2
  have h' := mul_le_mul_of_nonneg_left (hw (w/X.d)) hd.le
  rw [he] at h'
  rw [score_later] at h
  linarith only [h,h']

/-- One use of the fraction θ of the remaining duration. -/
lemma run_extend (hf : RunTail X V (θ*h) B D) (hD : 0 ≤ D) (hV : 1 < V) (hg : 0 < γ)
    (hv : X.speed 0 ≤ γ*(V-1)) (hb : b+γ ≤ 1) (hθb : 4*θ ≤ b) (hh : 0 < h) (hh' : 2*h ≤ l)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/13) (hr : 0 < r) (hr' : r ≤ 1) (hk : 12*θ*l*r ≤ h)
    (h₁ : 1 ≤ θ*l) (h₂ : l ≤ B) (h₃ : 12*θ*h/r ≤ ξ*((1-θ)*l)) (hE : 0 ≤ E)
    (x y : ℤ) (hx : |(x:ℝ)-y| ≤ b*l)
    (ih : ∀ z : ℤ, |(x:ℝ)-z| ≤ (b+ξ)*((1-θ)*l) →
      X.law.real (runFailure X V ((1-θ)*l) x z C) ≤ E) :
    X.law.real (runFailure X V l x y (h+C)) ≤ 4*D+E := by
  obtain ⟨hc,hL,hs,-⟩ := sticky_speed X
  have hl : 0 < l := by linarith
  have hu : 0 ≤ (1-θ)*l := mul_nonneg (by linarith) hl.le
  have hd : 0 ≤ θ*l := by linarith
  have ht : X.physical ((1-θ)*l) + X.physical (θ*l) = X.physical l := by
    rw [← X.physical_add hu hd]
    congr 1
    ring
  have hfl : ∀ w, (b+γ)*|w| ≤ X.speed w := fun w =>
    (mul_le_of_le_one_left (abs_nonneg w) hb).trans (hs w).2
  obtain ⟨p,hp,U,hU,hw,hsafe⟩ := safeVelocityStep X.speed hc hL V γ b l
    ((x:ℝ)-y) h θ r hV hg hv hfl (by linarith) hθb hl hx hh hh' hθ hθ' hr hr' hk
  obtain ⟨hi,hm⟩ := selection_fresh X.clocks (X.physical ((1-θ)*l)) (X.physical (θ*l)) y (p/X.d)
  have hi' : ∀ w ∈ insert p U, |w| ≤ V+1 := by
    intro w hw'
    rcases Finset.mem_insert.mp hw' with rfl|hw'
    · exact (abs_le.mpr hp).trans (by linarith)
    exact hw w hw'
  have hj : (insert p U).card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
  have hbad : X.law.real (runBad X ((1-θ)*l) (θ*l) y (θ*h) (insert p U)) ≤ 4*D :=
    (run_tests hf h₁ ((mul_le_of_le_one_left hl.le (by linarith)).trans h₂) _ y hi').trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hD)
  simp only [runFailure,missed_as_failed] at ih ⊢
  refine extend_delivery X.clocks zero_le (le_self_add.trans_eq ht)
    (G:=fun z => |(x:ℝ)-z| ≤ (b+ξ)*((1-θ)*l))
    (U:=fun z => rawLevel X ((1-θ)*l) (bestValue X.speed V ((1-θ)*l) ((x:ℝ)-z) - C))
    hi hm hE ih hbad ?_
  filter_upwards [run_winner X ((1-θ)*l) (θ*l) y p U (θ*h)] with ω hn hb'
  obtain ⟨k,hw',hlo,hup⟩ := hn hb'
  rw [ht] at hw'
  let z := selectedSite X.N X.B (X.physical ((1-θ)*l)) (X.physical (θ*l)) y (p/X.d) ω
  obtain ⟨hcost,hspeed⟩ := hsafe (X.d*k-X.drift*(θ*l)) ((z:ℝ)-y) hlo hup
  rw [show (x:ℝ)-y-((z:ℝ)-y) = (x:ℝ)-z by ring] at hcost hspeed
  refine ⟨hspeed.trans (by linarith only [h₃]),k,hw',?_⟩
  change rawLevel X l _ ≤ (k:ℝ)+rawLevel X ((1-θ)*l) (bestValue X.speed V ((1-θ)*l) ((x:ℝ)-z) - C)
  have hd := X.d_pos
  unfold rawLevel
  rw [div_le_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne']
  linarith only [hcost]

/-- The slope p reaches at least the distance (1-γ)l on its side. -/
lemma run_side {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {p : ℝ} (hl : 0 ≤ l)
    (h₁ : l*X.speed p-e ≤ X.score 0 l p y ω) (h₀ : X.score 0 l 0 y ω ≤ l*X.speed 0+e)
    (hV : X.speed 0 ≤ γ*(|p|-1)) (he : 2*e ≤ γ*l) :
    ∃ z, canReach (X.N ω) (X.B ω) (X.slab 0 l).val.1 (X.slab 0 l).val.2 z y ∧
      (1-γ)*l*|p| ≤ p*((z:ℝ)-y) := by
  obtain ⟨z,k,hk,hq⟩ := Diagram.score_winner (X := X) hn hd 0 l p y
  have h₂ : X.HasScore 0 l 0 z y ω (X.d*k-X.drift*l+0*((z:ℝ)-y)) := ⟨k,hk,rfl⟩
  have h₃ := h₂.le_score hn hd
  refine ⟨z,?_,?_⟩
  · change passage _ _ _ _ _ _ ≠ ⊥
    rw [hk]
    exact WithBot.coe_ne_bot
  have h₄ := mul_le_mul_of_nonneg_left ((sticky_speed X).2.2.1 p).2 hl
  have h₅ := mul_le_mul_of_nonneg_left hV hl
  linarith only [h₁,h₀,h₃,h₄,h₅,hq,he]

/-- Three passed tests give some path between the two sites. -/
lemma run_connect {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (hV : 0 < V)
    (hl : 0 ≤ l) (hr : X.speed 0 ≤ γ*(V-1)) (he : 2*e ≤ γ*l) (hx : |(x:ℝ)-y| ≤ (1-γ)*l)
    (ht : ∀ p ∈ ({0,V,-V} : Finset ℝ), |X.score 0 l p y ω - l*X.speed p| ≤ e) :
    ∃ q, X.HasScore 0 l 0 x y ω q := by
  have h₀ := sub_le_iff_le_add'.mp (abs_le.mp (ht 0 (by simp))).2
  have aux (p : ℝ) (hp : |p| = V) (hi : p ∈ ({0,V,-V} : Finset ℝ)) :=
    run_side (p:=p) hn hd hl (by linarith only [(abs_le.mp (ht p hi)).1]) h₀ (by rwa [hp]) he
  obtain ⟨i,hi,hi'⟩ := aux (-V) (by simp [abs_of_pos hV]) (by simp)
  obtain ⟨j,hj,hj'⟩ := aux V (abs_of_pos hV) (by simp)
  rw [abs_neg,abs_of_pos hV] at hi'
  rw [abs_of_pos hV] at hj'
  have hix : i ≤ x := by
    have h : (i:ℝ) ≤ x := le_of_mul_le_mul_left
      (by linarith only [hi',mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hV.le]) hV
    exact_mod_cast h
  have hxj : x ≤ j := by
    have h : (x:ℝ) ≤ j := le_of_mul_le_mul_left
      (by linarith only [hj',mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hV.le]) hV
    exact_mod_cast h
  have hle := (X.slab 0 l).2
  have hx' := (reach_interval (x:=x) hn hle).mpr
    ⟨((reach_interval hn hle).mp hi).1.trans hix,hxj.trans ((reach_interval hn hle).mp hj).2⟩
  obtain ⟨k,hk,_⟩ := optimal_weight hn hle hx'
  exact ⟨_,k,hk,rfl⟩

/-- Rewards of size more than M over the duration l, between any two sites. -/
def RunFloor (X : Diagram S) (l M D : ℝ) : Prop :=
  ∀ x y : ℤ, X.law.real {ω | ∃ q, X.HasScore 0 l 0 x y ω q ∧ M < |q|} ≤ D

/-- The last piece. Any path will do, once all rewards are at least -M. -/
lemma run_terminal (hf : RunTail X V e B D) (hF : RunFloor X l M D) (hD : 0 ≤ D) (hV : 0 < V)
    (hr : X.speed 0 ≤ γ*(V-1)) (hl : 1 ≤ l) (hB : l ≤ B) (he : 2*e ≤ γ*l)
    (hx : |(x:ℝ)-y| ≤ (1-γ)*l) (hc : c ≤ -M) :
    X.law.real (missedLink X.N X.B (X.physical l) x y (rawLevel X l c)) ≤ 4*D := by
  let U : Finset ℝ := {0,V,-V}
  have hh : ∀ w ∈ U, |w| ≤ V+1 := by
    intro w hw
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> simp [abs_of_pos hV]; linarith
  have hu : U.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  rw [← measureReal_congr (unjoined_missed X l x y c)]
  have h3 := (run_tests hf hl hB 0 y hh).trans
    (mul_le_mul_of_nonneg_right (show (U.card:ℝ) ≤ 3 by exact_mod_cast hu) hD)
  refine le_trans (real_event_le ?_) ((measureReal_union_le (runBad X 0 l y e U)
    {ω | ∃ q, X.HasScore 0 l 0 x y ω q ∧ M < |q|}).trans
      ((add_le_add h3 (hF x y)).trans_eq (by ring)))
  filter_upwards [X.kernel_search] with ω hn hm
  by_contra h
  rw [mem_union,not_or] at h
  obtain ⟨q,hq⟩ := run_connect hn.1 hn.2 hV (zero_le_one.trans hl) hr he hx
    (fun _ hw => run_passed h.1 hw)
  have hq' : |q| ≤ M := le_of_not_gt fun h' => h.2 ⟨q,hq,h'⟩
  exact hm ⟨q,hq,hc.trans (abs_le.mp hq').1⟩

end TetrominoDeposition.Mix
