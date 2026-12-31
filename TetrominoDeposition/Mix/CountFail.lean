/-
Le Chen. A failed test at a near site of one source, weighted with a
power of the number of near sites. The boxes may lie across the cut. After the redraw a lost
site is close to the box, so the number of near sites loses at most a power of the radius.
Book, Chapter 19, L:mix-count with E:mix-22.
-/
module

public import TetrominoDeposition.Cell.ReplayRedraw
public import TetrominoDeposition.Mix.CountWeight
public import TetrominoDeposition.Mix.CountLevels
public import TetrominoDeposition.Mix.SiteMeet
public import TetrominoDeposition.Mix.TestsCost

@[expose] public section
noncomputable section

open MeasureTheory Function Set
open scoped ENNReal

namespace TetrominoDeposition.Mix

open Graphical (Counts Time good)
open Ages (Diagram)
open Cell (ClockField clocksOf)
open Cell.SpatialTest Cell.BoxRedraw Cell.Competition

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {T r b : Time}

lemma winWeight_free (p : Time) (T r : Time) (y : ℤ) (h : ℝ) (l d j : ℕ) (i : ℤ) :
    winWeight X T r y h l d j i =
      siteWeight univ p (X.physical r) (X.physical T) y i (h / X.d) l d j := by
  unfold winWeight siteWeight siteGate
  simp only [preimage_univ]

/-- The reach of a lost site from the centre of a box of radius R. -/
def lostReach (U R : ℝ) : ℕ := ⌈R + 2 + 30 * max U R⌉₊ + 1

variable {om C c Dl : ℝ}

/-- One near site i and one local test about the site x₀, with the weights of the site i. -/
lemma one_weight (hc : 0 < c) (hom : om < 1) (body : CalmBody.{v} om C c Dl)
    (hr : r ≤ T) (hb : b ≤ T) (y : ℤ) (h : ℝ) (j : ℕ) (x₀ : ℤ) (L : ℕ) {q U : ℝ}
    {F₀ Q : Set ClockField}
    (hF : IsLocal (strip (slabSites x₀ (levelRad L 0 : Time))
      (X.physical (b - levelRad L 0 : Time)) (X.physical b)) F₀)
    (hFq : X.law {ω | clocksOf X.N X.B ω ∈ F₀} ≤ ENNReal.ofReal q)
    (hQm : MeasurableSet Q)
    (hQ : ∀ᵐ ω ∂X.law, clocksOf X.N X.B ω ∈ Q → ∀ J, r ≤ b →
      2 * ((levelRad L J : Time) : ℝ) < (b:ℝ) - r →
      RedrawTest U r b (sitesIn x₀ ((levelRad L J : Time) + 1)) (eClocks X ω) (sNoise X ω))
    (i : ℤ) :
    ∫⁻ ω, (F₀ ∩ Q).indicator (winWeight X T r y h 0 0 j i) (clocksOf X.N X.B ω) ∂X.law ≤
      ∑' J, 2 * (levelPrice om C c q L J * ∫⁻ ω, winWeight X T r y
        (h + Dl * (levelRad L J : Time)) (2 * lostReach U (levelRad L J : Time))
          (2 * lostReach U (levelRad L J : Time)) j i (clocksOf X.N X.B ω) ∂X.law) := by
  obtain ⟨Φ,D,h0,hΦ,hD',price,half,pair,calm⟩ := body S X x₀ r b L F₀ hF
  have hp : ∀ J, X.law {ω | clocksOf X.N X.B ω ∈ Φ J} ≤ levelPrice om C c q L J := by
    rintro (_ | J)
    · rw [h0]; exact hFq
    · exact price J
  have hs : ∑' J, X.law {ω | clocksOf X.N X.B ω ∈ Φ J} ≠ ⊤ :=
    ne_top_of_le_ne_top (levelPrice_sum hc hom q L) (tsum_le_tsum hp)
  have key := failed_weights X.clocks (fun J => slabSites x₀ (levelRad L J : Time))
    (fun J => X.physical (b - levelRad L J : Time)) (r := X.physical b)
    (fun J => phys_mono X tsub_le_self) (Φ := Φ) (D := D) (Q := Q)
    (f := winWeight X T r y h 0 0 j i)
    (g := fun J => winWeight X T r y (h + Dl * (levelRad L J : Time))
      (2 * lostReach U (levelRad L J : Time)) (2 * lostReach U (levelRad L J : Time)) j i)
    hΦ hD' hQm (winWeight_meas X _ _ _ _ _ _ _ _) (fun J => winWeight_meas X _ _ _ _ _ _ _ _)
    hs half
    (fun J => by
      have q1 := Measure.quasiMeasurePreserving_fst (μ := X.law) (ν := X.law)
      filter_upwards [pair J, q1.ae (site_reads X), q1.ae hQ, q1.ae (calm J),
        q1.ae (Cell.search_event X.clocks.1),
        redraw_site_reads X (tsub_le_self : b - levelRad L J ≤ b)
          (slabSites x₀ (levelRad L J : Time))] with w hw read far near hg read' hE pass hn
      obtain ⟨A,K,G,hG,hKG,P⟩ := hw pass hn
      set R : Time := levelRad L J with hR
      have hR1 : (1:ℝ) ≤ R := levelRad_one L J
      have hM : (1:ℝ) ≤ max U R := hR1.trans (le_max_right _ _)
      have reach : (R:ℝ) + 1 + 30 * max U R < lostReach U R := by
        unfold lostReach
        push_cast
        linarith [Nat.le_ceil ((R:ℝ) + 2 + 30 * max U R)]
      have small : ∀ k : ℤ, |(k:ℝ) - x₀| ≤ R + 1 + 30 * max U R →
          |k - x₀| < ((lostReach U R : ℕ) : ℤ) := by
        intro k hk
        have : (((|k - x₀| : ℤ)) : ℝ) < ((lostReach U R : ℕ) : ℝ) := by
          push_cast
          exact lt_of_le_of_lt hk reach
        exact_mod_cast this
      have all : ∀ k ∈ siteSet (clocksOf X.N X.B w.1) (X.physical r) (X.physical T) y (h / X.d),
          k ∈ siteSet (boxRedraw X (slabSites x₀ (R:ℝ)) (b - R) b (clocksOf X.N X.B w.1)
              (clocksOf X.N X.B w.2)) (X.physical r) (X.physical T) y ((h + Dl * R) / X.d) ∨
            ∃ a ∈ ({x₀} : Finset ℤ), |k - a| < ((lostReach U R : ℕ) : ℤ) ∧
              ∃ k' ∈ siteSet (boxRedraw X (slabSites x₀ (R:ℝ)) (b - R) b (clocksOf X.N X.B w.1)
                (clocksOf X.N X.B w.2)) (X.physical r) (X.physical T) y ((h + Dl * R) / X.d),
                |k' - a| < ((lostReach U R : ℕ) : ℤ) := by
        intro k hk
        have hk' := (read T r hr y h k).1 hk
        have grow : h + 2 * (2*K + G) ≤ h + Dl * R := by linarith
        rcases le_or_gt b r with hbr | hrb
        · exact Or.inl ((read' T r hr y _ k).2 ((P.keep_site hG hbr hr hk').mono grow))
        · have test : ∀ (s : Time) (f : Bool) (z : ℤ) (c : List ℤ) (k : ℤ) (q : ℝ), s ≤ b →
              before f r s → |(z:ℝ) - x₀| ≤ R + 1 →
              NoiseRoute X.d (fieldE X (clocksOf X.N X.B w.1)) (fieldS X (clocksOf X.N X.B w.1))
                r f s z c k q → |(k:ℝ) - z| ≤ 30 * max U R := by
            intro s f z c k q hs hf hz hk
            rcases le_or_gt ((b:ℝ) - r) (2 * R) with h1 | h1
            · have t := near pass hrb.le h1
              refine ((t.calmer (unit_pos X).le (mesh_le_one X) (mem_sitesIn.2 hz)
                ⟨before_le hf,hs⟩ ⟨le_rfl,before_le hf⟩ hk).1).trans ?_
              linarith [le_max_right U (R:ℝ)]
            · have t := far hE J hrb.le h1
              refine ((t.calmer (unit_pos X).le (mesh_le_one X) (mem_sitesIn.2 hz)
                ⟨before_le hf,hs⟩ ⟨le_rfl,before_le hf⟩ hk).1).trans ?_
              linarith [le_max_left U (R:ℝ)]
          rcases P.move_site hG tsub_le_self hrb.le hb (by linarith) test hk' with
            g | ⟨g1,k',g2,g3⟩
          · exact Or.inl ((read' T r hr y _ k).2 (g.mono grow))
          · exact Or.inr ⟨x₀,Finset.mem_singleton_self _,small k g1,k',
              (read' T r hr y _ k').2 (g2.mono grow),small k' g3⟩
      rw [winWeight_free X (X.physical b), winWeight_free X (X.physical b)]
      exact weight_step ({x₀} : Finset ℤ) (K := lostReach U R)
        (redraw_later (phys_mono X tsub_le_self)
          (Cell.Competition.field_path hg.1.1 (X.B w.1)) _ le_rfl)
        all le_rfl (by simp))
  rw [h0] at key
  exact key.trans (tsum_le_tsum fun J => mul_le_mul_right (mul_le_mul_left (hp J) _) _)

/-- The numbers of one box: the factor of the weights is a power of the radius. -/
lemma lost_factor {B U R : ℝ} {e : ℕ} (j : ℕ) (hB : 1 ≤ B) (he : 1 ≤ e) (hR : 1 ≤ R)
    (hU : U ≤ B * R ^ e) :
    (((2 * (2 * lostReach U R) + 1) * (2 * lostReach U R + 1) ^ j : ℕ) : ℝ) ≤
      (145 * B) ^ (j+1) * R ^ (e * (j+1)) := by
  have hR' : R ≤ B * R ^ e := by
    have h1 : R ≤ R ^ e := le_self_pow₀ hR (by omega)
    have h2 : R ^ e ≤ B * R ^ e := le_mul_of_one_le_left (by positivity) hB
    linarith
  have hV : max U R ≤ B * R ^ e := max_le hU hR'
  have h0 : 0 ≤ max U R := by linarith [le_max_right U R]
  have hK : (lostReach U R : ℝ) ≤ 36 * (B * R ^ e) := by
    unfold lostReach
    push_cast
    have := (Nat.ceil_lt_add_one (show 0 ≤ R + 2 + 30 * max U R by linarith)).le
    linarith
  have h1 : (1:ℝ) ≤ B * R ^ e := hR.trans hR'
  have a : (2 * (2 * (lostReach U R : ℝ)) + 1) ≤ 145 * (B * R ^ e) := by linarith
  have b : (2 * (lostReach U R : ℝ) + 1) ≤ 145 * (B * R ^ e) := by linarith
  push_cast
  calc _ ≤ (145 * (B * R ^ e)) * (145 * (B * R ^ e)) ^ j := by gcongr
    _ = _ := by rw [pow_mul, ← mul_pow, pow_succ]; ring

/-- **One test at all near sites, with the weights.** -/
theorem weight_loss (hc : 0 < c) (hom : om < 1) (body : CalmBody.{v} om C c Dl)
    (hr : r ≤ T) (hb : b ≤ T) (y : ℤ) (h : ℝ) (j : ℕ) (L : ℕ) {q U B : ℝ} {e : ℕ}
    (hB : 1 ≤ B) (he : 1 ≤ e) (hU : U ≤ B * (2 ^ L) ^ e) (x : ℤ)
    {F₀ Q : ℤ → Set ClockField}
    (hF : ∀ i, IsLocal (strip (slabSites (i+x) (levelRad L 0 : Time))
      (X.physical (b - levelRad L 0 : Time)) (X.physical b)) (F₀ i))
    (hFq : ∀ i, X.law {ω | clocksOf X.N X.B ω ∈ F₀ i} ≤ ENNReal.ofReal q)
    (hQm : ∀ i, MeasurableSet (Q i))
    (hQ : ∀ i, ∀ᵐ ω ∂X.law, clocksOf X.N X.B ω ∈ Q i → ∀ J, r ≤ b →
      2 * ((levelRad L J : Time) : ℝ) < (b:ℝ) - r →
      RedrawTest U r b (sitesIn (i+x) ((levelRad L J : Time) + 1)) (eClocks X ω) (sNoise X ω)) :
    ∑' i : ℤ, ∫⁻ ω, (F₀ i ∩ Q i).indicator (winWeight X T r y h 0 0 j i)
        (clocksOf X.N X.B ω) ∂X.law ≤
      ∑' J, 2 * (levelPrice om C c q L J * (ENNReal.ofReal
        ((145 * B) ^ (j+1) * (2 ^ (L + 9*J)) ^ (e * (j+1))) *
          winnerMoment X T r y (j+1) (h + Dl * 2 ^ (L + 9*J)))) := by
  refine (tsum_le_tsum fun i => one_weight X hc hom body hr hb y h j (i+x) L (hF i) (hFq i)
    (hQm i) (hQ i) i).trans ?_
  rw [tsum_comm]
  refine tsum_le_tsum fun J => ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine mul_le_mul_right (mul_le_mul_right ((winWeight_moment_le X hr y _ _ _ j).trans ?_) _) _
  rw [levelRad_coe]
  refine mul_le_mul_left ?_ _
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal (lost_factor j hB he (one_le_pow₀ one_le_two) (hU.trans ?_))
  have h1 : (2:ℝ) ^ L ≤ 2 ^ (L + 9*J) := pow_le_pow_right₀ one_le_two (by omega)
  gcongr

end TetrominoDeposition.Mix
