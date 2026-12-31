/-
Le Chen. The two interfaces, from the interval lemma. Book, Chapter 16 (offers on finite
lists).
-/
module

public import TetrominoDeposition.Shells.OrdinarySupplyTarget
public import TetrominoDeposition.Shells.Variables.ScaleRatios

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Shells.Intervals

open Cell (AxisZ)
open Diameter
open Variables (Scales)

variable {X : AxisZ} {a T v e e' w w' : ℝ} {m : ℕ} {p : History} {c d : Layer}

lemma compare {f : Price} (h : Contender (slab a T X) f e p) {q : History}
    (hq : slab a T X q) (hf : ∀ r, f p.start p.finish r → f q.start q.finish r) :
    p.cost v ≤ q.cost v + e := by
  obtain ⟨g, ⟨M, s, hM, ⟨hp, r, hr, hs⟩, hg⟩, hge⟩ := h
  rcases hM with ⟨-, h0⟩ | ⟨M', hM', h0⟩
  · exact absurd h0 (by simp)
  have h1 : r + (q.reward : ℝ) ≤ M' := hM'.2 ⟨q, hq, r, hf r hr, rfl⟩
  have h2 : M = M' := by exact_mod_cast h0
  have h3 : p.duration = q.duration := by
    simp only [History.duration, hp.2.1, hp.2.2, hq.2.1, hq.2.2]
  unfold History.cost
  rw [h3]
  linarith

/-- The reduction from lists: only the pair used by p has to be short. -/
theorem listed {l : Layout m} {r : Fin m → ℝ} (h : Contender (slab a T X) (l.price r) e p)
    (hl : ∀ ends, l = .pairs ends → |(p.finish : ℝ) - p.start| ≤ w) :
    Nearly X (before a) (after (a+T)) v w e p := by
  have hp : slab a T X p := by obtain ⟨_, ⟨_, _, _, ⟨hp, -⟩, -⟩, -⟩ := h; exact hp
  refine ⟨hp, ?_⟩
  cases l with
  | free site =>
    refine .inl fun q hq hs => compare h hq fun r hr => ?_
    obtain ⟨s, t, h1, h2, h3⟩ := hr
    exact ⟨s, t, hs ▸ h1, h2, h3⟩
  | pairs ends =>
    exact .inr ⟨hl ends rfl, fun q hq => compare h hq.1 fun r hr => by rwa [hq.2.1, hq.2.2]⟩

lemma Nearly.mono (h : Nearly X c d v w e p) (hw : w ≤ w') (he : e ≤ e') :
    Nearly X c d v w' e' p := by
  refine ⟨h.1, h.2.imp (fun h q hq hs => (h q hq hs).trans (add_le_add_right he _))
    fun h => ⟨h.1.trans hw, fun q hq => (h.2 q hq).trans (add_le_add_right he _)⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → AxisZ} {S : Scales} {V : ℝ → ℝ}

lemma slab_time (a T : ℝ) : time (after (a+T)) - time (before a) = T := by
  change a+T-a = T; ring

theorem ordinary_of_intervals (s : S.Physical V) (h : Intervals P f S v) :
    Diameter.Ordinary P f S v := by
  intro K hK
  obtain ⟨C, k, n, hC, -, -, h⟩ := h (2*K) (by linarith)
  refine ⟨C, k, n, hC, fun a T t D y ht htT hD hy => ?_⟩
  intro L size m l hl r
  have hT := ht.trans htT
  have hT0 := s.t₀_pos.trans_le hT
  have hW := (s.W_pos hT0).le
  refine le_trans (measureReal_mono ?_) (h a T 0 y hT hy)
  rintro ω ⟨p, hp, hbad⟩ good
  apply hbad
  have hs : |(p.start:ℝ)| ≤ (D+K) * S.W T ∧
      ∀ ends, l = .pairs ends → |(p.finish:ℝ) - p.start| ≤ 2*K * S.W T := by
    obtain ⟨_, ⟨_, _, _, ⟨-, r', hr', -⟩, -⟩, -⟩ := hp
    cases l with
    | free site =>
      obtain ⟨_, _, ⟨i, hi, -⟩, -, -⟩ := hr'
      refine ⟨?_, fun _ h => by cases h⟩
      have := hl i
      rw [hi] at this
      nlinarith
    | pairs ends =>
      obtain ⟨i, hi, -⟩ := hr'
      have h1 := hl i
      rw [hi] at h1
      refine ⟨by nlinarith [h1.1], fun _ _ => ?_⟩
      refine (abs_sub _ _).trans ?_
      linarith [h1.1, h1.2]
  have hq := slab_time a T
  have key := good (D+K) t (by linarith) ht
  have e : y + Real.log (2 + T/t) + Real.log (2 + (D+K)) = L := by
    simp only [L, add_assoc]
  rw [e] at key
  have key := (key size (before a) (after (a+T)) (.inl rfl) (.inr (.inl rfl)) le_rfl le_rfl
    (by rw [hq]; exact htT) p.start (by simpa using hs.1)).2.2 p rfl
  rw [hq] at key
  refine key (Nearly.mono (listed (w := 2*K*S.W T) hp hs.2) le_rfl ?_)
  have := s.pos t (s.t₀_pos.trans_le ht)
  nlinarith

theorem pairs_of_intervals (s : S.Physical V) (h : Intervals P f S v) :
    Interior.PairControl P f S v := by
  intro K hK δ hδ
  let Q := S.R * 8^S.b
  have hQ : 0 ≤ Q := by have := s.R_pos; positivity
  obtain ⟨C, k, n, hC, -, -, h⟩ := h (2*K+Q) (by linarith)
  have hC0 : 0 < C := by linarith
  let u := max 1 (Real.log (C/δ))
  have hu : C * Real.exp (-u) ≤ δ := by
    have h1 : Real.exp (-u) ≤ δ/C := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div,
        ← Real.exp_log (show 0 < C/δ by positivity)]
      exact Real.exp_le_exp.mpr (le_max_right _ _)
    calc _ ≤ C * (δ/C) := mul_le_mul_of_nonneg_left h1 hC0.le
      _ = δ := by field_simp
  let L := u + Real.log (2+8) + Real.log (2+K)
  refine ⟨max 1 (C*L^k), le_max_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop (8*S.t₀), eventually_ge_atTop (8*(C*L^n))] with t h1 h2 a y
  have ht : S.t₀ ≤ t/8 := by linarith
  have ht0 := s.t₀_pos.trans_le ht
  have ht8 : t/8 ≤ t := by linarith
  have hT : S.t₀ ≤ t := ht.trans ht8
  have h8 : t/(t/8) = 8 := div_div_cancel₀ (ht0.trans_le ht8).ne'
  refine le_trans (measureReal_mono ?_) ((h a t y u hT (le_max_left _ _)).trans hu)
  rintro ω ⟨p, ⟨hp1, hp2, hp⟩, hbad⟩ good
  apply hbad
  have hq := slab_time a t
  have key := good K (t/8) hK ht
  have e : u + Real.log (2 + t/(t/8)) + Real.log (2+K) = L := by
    rw [h8]
  rw [e] at key
  have hp1' : |(p.start:ℝ)-y| ≤ K*S.W t := hp1
  have hp2' : |(p.finish:ℝ)-y| ≤ K*S.W t := hp2
  have hW := (s.W_pos (ht0.trans_le ht8)).le
  have hB := (s.pos _ ht0).le
  have hdist : |(p.finish:ℝ)-p.start| ≤ 2*K*S.W t := by
    have := abs_sub_le (p.finish:ℝ) y p.start
    rw [abs_sub_comm (y:ℝ)] at this
    linarith
  have key := (key (by linarith) (before a) (after (a+t)) (.inl rfl) (.inr (.inl rfl)) le_rfl
    le_rfl (by rw [hq]; exact ht8) p.start hp1').2.2 p rfl
  rw [hq] at key
  have near := listed (l := .pairs fun _ : Fin 1 => (p.start, p.finish)) (r := fun _ => 0)
    (v := v) (w := 2*K*S.W t) hp (fun _ _ => hdist)
  have hBt : S.B t ≤ Q * S.B (t/8) := by
    have := s.upperRatio ht ht8
    rwa [h8] at this
  have r := key (Nearly.mono near (by nlinarith) (by nlinarith))
  intro b c hb hc hbc h' hs'
  obtain ⟨r1, r2⟩ := r b c hb hc hbc hs'
  have h0 := ht0.trans_le hs'
  have hm := le_max_right 1 (C*L^k)
  exact ⟨r1.trans (mul_le_mul_of_nonneg_right hm (s.pos _ h0).le),
    fun x z hx hz h3 h4 => (r2 x z hx hz h3 h4).trans
      (mul_le_mul_of_nonneg_right hm (s.W_pos h0).le)⟩

end TetrominoDeposition.Shells.Intervals
