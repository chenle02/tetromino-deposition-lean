/-
Le Chen. A connection in the representative does not exit the tested window. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Excursion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (AxisZ)
variable {X Y : AxisZ} {S : Scales} {F : Shape} {V : ℝ → ℝ}
  {T A R v B₀ ε γ Z C u M h ρ E : ℝ} {j m N : ℕ} {I : Band} {o : ZeroOption}
  {a b : Layer} {p : History} {x y : ℤ}

variable {G L W : ℝ}

lemma Single.confined (H : Single F I v ε T γ E W Y) (hc : Cutting Y)
    (s : S.Physical V) (f : F.Valid S V B₀)
    (lin : LinearAt S F T) (ht : 1 ≤ T) (hg : 0 < γ) (hE : 0 ≤ E) (he : ε ≤ 1/2)
    (hu : 2*(2*G+3*E) ≤ L*S.B T)
    (hW : M ≤ W) (hW' : M + (1+F.C*L)*S.W T ≤ W)
    (hp : Endpoints Y none a b x y p) (hl : left I ≤ time a)
    (hr : time b ≤ right I) (hh : time b - time a ≤ T)
    (hx : |(x:ℝ)| ≤ M) (hy : |(y:ℝ)| ≤ M) (hcost : p.cost v ≤ 2*G+E) :
    Box p none W := by
  rcases hp with ⟨⟨hp,rfl,rfl⟩,rfl,rfl⟩
  intro c h
  have ha := time_mono h.2.1
  have hb := time_mono h.2.2
  have h1 := cut_endpoints hc hp (on_first hp) h h.2.1
  rw [at_first hp] at h1
  have h2 := cut_endpoints hc hp h (on_last hp) h.2.2
  have l := H.price f he ht hg hE h1 hl (hb.trans hr) (by linarith)
    (min_le_of_left_le (hx.trans hW))
  have r := H.price f he ht hg hE h2 (hl.trans ha) hr (by linarith)
    (min_le_of_right_le (hy.trans hW))
  have h3 := f.nonneg _ ((p.site p.last:ℝ) - p.site c) (sub_nonneg.mpr hb)
  rw [cost_split hc hp h v] at hcost
  exact from_anchor hx (lin.disp s f (by linarith) (sub_nonneg.mpr ha)
    (by linarith) (by linarith only [l,r,h3,hcost,hu])) hW'

lemma Exhibits.offer (ex : Exhibits F I v ε T γ E W X)
    (cut : ∀ Y, RegularAxis Y → Cutting Y) (s : S.Physical V)
    (f : F.Valid S V B₀) (lin : LinearAt S F T)
    (ht : 1 ≤ T) (hg : 0 < γ) (hE : 0 ≤ E) (he : ε ≤ 1/2)
    (hu : 2*(2*G+3*E) ≤ L*S.B T)
    (hW : M ≤ W) (hW' : M + (1+F.C*L)*S.W T ≤ W)
    (ha : IsLayer o a) (hb : IsLayer o b) (hp : Passive a b)
    (hl : left I ≤ time a) (hr : time b ≤ right I) (hh : time a < time b)
    (hd : time b - time a ≤ T) (hc : E*toll T γ (time b-time a) ≤ time b-time a) :
    Offer F v ε M G (E*toll T γ (time b-time a)) X o a b := by
  obtain ⟨hx,cx,Y,hy,cy,mxy,H⟩ := ex
  have hab := (earlier hh).le
  intro x i h1 h2 hcone hprice
  have hy' : |((x+i:ℤ):ℝ)| ≤ M := by rwa [Int.cast_add]
  have heq : ((x+i:ℤ):ℝ) - x = i := by simp
  have hf := (H a b ((hp.sub le_rfl hab).layer ha none) ((hp.sub hab le_rfl).layer hb none)
    hab hl hr hd x (x+i) (min_le_of_left_le (h1.trans hW))).2
  rw [heq] at hf
  obtain ⟨p,hen,hw⟩ := hf (sub_pos.mpr hh) hcone hc
  have hsmall : p.cost v ≤ 2*G+E := by
    have h4 := mul_le_mul_of_nonneg_right he (f.nonneg _ (i:ℝ) (sub_nonneg.mpr hh.le))
    have hh' := f.nonneg _ (i:ℝ) (sub_nonneg.mpr hh.le)
    linarith [mul_le_of_le_one_right hE (toll_one ht hg hd)]
  have hbox := H.confined (cut _ hy) s f lin ht hg hE he hu hW hW' hen hl hr hd h1 hy' hsmall
  refine ⟨p,hp.endpoints (o:=none) ?_ o,hw⟩
  rcases hen with ⟨⟨hen,rfl,rfl⟩,hs,ht⟩
  exact ⟨⟨valid_match mxy.symm hy hx cy cx hl hr hbox hen,rfl,rfl⟩,hs,ht⟩

lemma exhibits_up (hR : 1 ≤ R)
    (h : ∀ I, span I ≤ R → Exhibits F I v ε T γ E W X)
    (cut : ∀ Y, RegularAxis Y → Cutting Y) (s : S.Physical V)
    (f : F.Valid S V B₀) (lin : LinearAt S F T)
    (ht : 1 ≤ T) (hg : 0 < γ) (hE : 0 ≤ E) (he : ε ≤ 1/2)
    (hu : 2*(2*G+3*E) ≤ L*S.B T)
    (hW : M ≤ W) (hW' : M + (1+F.C*L)*S.W T ≤ W) :
    LeafUpper F T γ R M G v ε E X o := by
  intro I a b ha hb hp hl hr hh hd hl' hT hc
  exact (h I (band_size hR hl hr hh.le hd hl')).offer cut s f lin ht hg hE he hu hW hW'
    ha hb hp hl hr hh hT hc

end TetrominoDeposition.Shells.Variables
