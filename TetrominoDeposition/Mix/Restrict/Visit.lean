/-
Le Chen. The deterministic part along the path: a winning path that
visits x at a time in a short clock interval (a, t]. The visit is moved to the ends of the
interval by two stays at x. So only the ends of a fixed grid are tested, and the price of a
stay is the S noise at x. Book, Chapter 19, proof of L:mix-local.
-/
module

public import TetrominoDeposition.Mix.Restrict.Safe
public import TetrominoDeposition.Mix.ScoreSticky
public import TetrominoDeposition.Endgame.LocalBoundary
public import TetrominoDeposition.Endgame.LocalPrefix

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Restrict

open Graphical Cell Bridge
open Ages (Diagram)
open Endgame (Cut Within distance linearProfile)

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {ω : S} {P : Profile ℝ}
  {s p a t u : Time} {A K z c : ℝ} {x y i : ℤ}

/-- The S noise at x moves by at most c up to the end of the interval. -/
def Quiet (X : Diagram S) (c : ℝ) (a t : Time) (x : ℤ) (ω : S) : Prop :=
  ∀ v ∈ Icc a t, |sNoise X ω x t - sNoise X ω x v| ≤ c

/-- A stay on a sticky interval, with its weight. -/
lemma stay_weight (hn : regular (X.N ω)) (h : a ≤ t) (x : ℤ) :
    ∃ k ∈ weightsAt (X.N ω) (marks (X.B ω)) (clock X a) (clock X t) x x,
      sNoise X ω x t - sNoise X ω x a ≤ X.d * k - X.drift * ((t:ℝ) - a) := by
  obtain ⟨k,hk,hle⟩ := stay_count (b := X.B ω) hn ((clock X).monotone h) x
  refine ⟨k,hk,(marks_noise X hn h x).trans ?_⟩
  have h1 : (X.N ω x (clock X t) : ℝ) - X.N ω x (clock X a) ≤ k := by exact_mod_cast hle
  linarith [mul_le_mul_of_nonneg_left h1 X.d_pos.le]

lemma weight_join {n : Counts} {b : Marks} {r v w : Time} {j l : ℤ} (h1 : r ≤ v) (h2 : v ≤ w)
    (hj : j ∈ weightsAt n b r v i x) (hl : l ∈ weightsAt n b v w x y) :
    j + l ∈ weightsAt n b r w i y := by
  obtain ⟨cs,hc⟩ := hj
  obtain ⟨es,he⟩ := hl
  exact ⟨es ++ cs, join_route h1 h2 he hc⟩

/-- The gain at the site of the visit is paid by the penalty of the rest of the path. -/
lemma visit_cost (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (hA : 0 < A) (hAK : A ≤ K)
    (hKA : K ≤ 2*A) (hz : 0 ≤ z) (hau : a ≤ u) (hut : u ≤ t) (hts : t ≤ s)
    (hx : Safe X A K z t x ω P) (hc : Calm X K z a ((s:ℝ) - a) y ω) (hq : Quiet X c a t x ω)
    {f l : ℤ} (hf : f ∈ weightsAt (X.N ω) (marks (X.B ω)) 0 (clock X u) i x)
    (hl : l ∈ weightsAt (X.N ω) (marks (X.B ω)) (clock X u) (clock X s) x y) :
    P i + X.d * (f + l) - X.drift * s + distance x y/(4*A) ≤
      P x + 5*(z*A) + 3*c + ((s:ℝ) + (t - a)) * X.speed 0 := by
  obtain ⟨k,hk,hk'⟩ := stay_weight hn.1 hut x
  obtain ⟨j,hj,hj'⟩ := stay_weight hn.1 hau x
  have q1 := (abs_le.1 (hq u ⟨hau,hut⟩)).1
  have q2 := (abs_le.1 (hq u ⟨hau,hut⟩)).2
  have q3 := (abs_le.1 (hq a ⟨le_rfl,hau.trans hut⟩)).1
  have has : a ≤ s := hau.trans (hut.trans hts)
  have w1 := weight_join bot_le ((clock X).monotone hut) hf hk
  have w2 := weight_join ((clock X).monotone hau) ((clock X).monotone (hut.trans hts)) hj hl
  obtain ⟨p,rfl⟩ := exists_add_of_le has
  obtain ⟨v1,h1,e1⟩ := route_score X (a := 0) (p := t) hn (by rwa [zero_add, clock_zero])
  obtain ⟨v2,h2,e2⟩ := route_score X hn w2
  have g1 := gain_up hn hd hA hAK hKA hz hx (by simpa using h1)
  have hp : ((a + p : Time) : ℝ) - a = p := by rw [NNReal.coe_add]; ring
  rw [hp] at hc
  have g2 := calm_path hn hd hA hAK hKA hz hc h2
  have hdist : 0 ≤ distance i x/(8*A) := div_nonneg (abs_nonneg _) (by positivity)
  push_cast at e1 e2 ⊢
  linarith

/-- A site visited in a tested interval is within 576zA² of y. -/
theorem visit_near (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (hA : 1 ≤ A) (hAK : A ≤ K)
    (hKA : K ≤ 2*A) (hz : 1 ≤ z) (hau : a ≤ u) (hut : u ≤ t) (hts : t ≤ s) (hat : (t:ℝ) - a ≤ 1)
    (hy : Safe X A K z s y ω P) (hx : Safe X A K z t x ω P)
    (hc : Calm X K z a ((s:ℝ) - a) y ω) (hq : Quiet X (10*z) a t x ω)
    {f l : ℤ} (hf : f ∈ weightsAt (X.N ω) (marks (X.B ω)) 0 (clock X u) i x)
    (hl : l ∈ weightsAt (X.N ω) (marks (X.B ω)) (clock X u) (clock X s) x y)
    (hw : P i + X.d * (f + l) - X.drift * s = X.evolve s P ω y) :
    distance x y ≤ 576*(z*A^2) := by
  have hA0 : 0 < A := one_pos.trans_le hA
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have h1 := visit_cost hn hd hA0 hAK hKA hz0 hau hut hts hx hc hq hf hl
  have h2 := gain_low hn hd hA0 hAK hKA hz0 hy
  have h3 := (le_abs_self _).trans (profile_path hA0 hy.1 x)
  change _ ≤ X.evolve s P ω y - P y - s * X.speed 0 at h2
  obtain ⟨-,-,h0,hg⟩ := sticky_speed X
  have hg0 : 0 ≤ X.speed 0 := by simpa using (h0 0).2
  have he := Real.exp_one_lt_d9
  have h4 : ((t:ℝ) - a) * X.speed 0 ≤ 31 := by nlinarith
  have hzA : z ≤ z*A := le_mul_of_one_le_right hz0 hA
  have e : distance x y/(4*A) = 2*(distance x y/(8*A)) := by field_simp; ring
  have h5 : distance x y/(8*A) ≤ 72*(z*A) := by
    rw [e] at h1
    linarith
  rw [div_le_iff₀ (by positivity)] at h5
  nlinarith

/-- **Exits.** The interval [0, s] is cut at the points of a grid. If the end (s, y) is safe,
and at every step the two sites at the distance ⌊r⌋ are safe and quiet and the window to y is
calm, then no winning path leaves the radius r. -/
theorem path_near (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (hA : 1 ≤ A) (hAK : A ≤ K)
    (hKA : K ≤ 2*A) (hz : 1 ≤ z) {r : ℝ} (hr : 1152*(z*A^2) < r) (hy : Safe X A K z s y ω P)
    (T : ℕ → Time) (N : ℕ) (hT0 : T 0 = 0) (hTN : T N = s) (hmono : Monotone T)
    (hstep : ∀ j, ((T (j+1):Time):ℝ) - T j ≤ 1)
    (hc : ∀ j < N, Calm X K z (T j) ((s:ℝ) - T j) y ω)
    (hx : ∀ j < N, ∀ x : ℤ, (x = y + (⌊r⌋₊:ℕ) ∨ x = y - (⌊r⌋₊:ℕ)) →
      Safe X A K z (T (j+1)) x ω P ∧ Quiet X (10*z) (T j) (T (j+1)) x ω) (hN : 0 < N) (k : Cut) :
    (P,ω) ∉ strays X k s y r := by
  rintro ⟨⟨cs,i,q⟩,hp,he,ho⟩
  have hA2 : 1 ≤ z*A^2 := one_le_mul_of_one_le_of_one_le hz (one_le_pow₀ hA)
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨a,d,he',hx'⟩ := Endgame.exit_prefix hp hr0 ho
  obtain ⟨u,l,f,hu,hl,hf,hq⟩ := Endgame.prefix_time hp a d he'
  set x := y + a.sum with hxdef
  have hu' : u ≤ clock X s := by rwa [← clock_eq]
  obtain ⟨v,rfl⟩ := (clock X).surjective u
  have hvs : v ≤ s := (clock X).le_iff_le.1 hu'
  obtain ⟨j,hj,hj1,hj2⟩ : ∃ j < N, T j ≤ v ∧ v ≤ T (j+1) := by
    classical
    have hex : ∃ m, v ≤ T (m+1) := ⟨N-1, by rw [Nat.sub_add_cancel hN, hTN]; exact hvs⟩
    refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
    · have := Nat.find_min' hex (show v ≤ T (N-1+1) by
        rw [Nat.sub_add_cancel hN, hTN]; exact hvs)
      omega
    · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0, hT0]; exact bot_le
      · have := Nat.find_min hex (Nat.sub_lt h0 one_pos)
        have e : T (Nat.find hex - 1 + 1) = T (Nat.find hex) :=
          congrArg T (Nat.sub_add_cancel h0)
        exact e.symm.le.trans (not_le.1 this).le
  obtain ⟨hx1,hx2⟩ := hx j hj x hx'
  have hle : T (j+1) ≤ s := hTN ▸ hmono hj
  have hw : P i + X.d * (f + l) - X.drift * s = X.evolve s P ω y := by
    have h3 := congrArg (X.d * ·) he
    simp only [offer_sticky, height_evolve] at h3
    change q = f + l at hq
    rw [hq] at h3
    push_cast at h3
    linarith
  have h := visit_near hn hd hA hAK hKA hz hj1 hj2 hle (hstep j) hy hx1 (hc j hj) hx2
    ⟨d,hf⟩ ⟨a,by rw [clock_eq] at hl; exact hl⟩ hw
  have hd' : distance x y = (⌊r⌋₊:ℝ) := by
    rcases hx' with hl | hl <;> rw [hl] <;> simp [distance]
  rw [hd'] at h
  have := Nat.lt_floor_add_one r
  linarith

end TetrominoDeposition.Mix.Restrict
