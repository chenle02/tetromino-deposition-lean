/-
Le Chen. Pure integer arithmetic at the first separation of the two rightmost
positions: given adjacent-separation constraints from three selected paths and
uniqueness of the E-launch site, the positions at separation are z and z+1 and an
E launch occurs at site z or site z+1.
-/
module

public import TetrominoDeposition.Exchange.PriceCoresTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Exchange.PriceIdentity

lemma transition_arith (P : ℤ → Prop) (z m' m c ba da db dj : ℤ)
    (hzm : z < m') (hba : ba = z + da) (hbm : ba ≤ m)
    (hcb : m = c + db) (hcz : c ≤ z) (hjm : m = m' + dj)
    (hda : da = 0 ∨ da = 1 ∨ da = -1) (hdb : db = 0 ∨ db = 1 ∨ db = -1)
    (hdj : dj = 0 ∨ dj = 1 ∨ dj = -1)
    (hPa : da ≠ 0 → P z) (hPb : db ≠ 0 → P c) (hPJ : dj ≠ 0 → P m')
    (hPuniq : ∀ x y, P x → P y → x = y) :
    m' = z + 1 ∧ (P z ∨ P (z + 1)) := by
  rcases hda with rfl | rfl | rfl
  ·
    rcases hdb with rfl | rfl | rfl
    ·
      rcases hdj with rfl | rfl | rfl
      ·
        exfalso
        omega
      ·
        have hpj_f : P m' := hPJ (by norm_num)
        exfalso
        omega
      ·
        have hpj_f : P m' := hPJ (by norm_num)
        refine ⟨by omega, ?_⟩
        right
        have he_g : m' = (z + 1) := by omega
        exact he_g ▸ hpj_f
    ·
      rcases hdj with rfl | rfl | rfl
      ·
        have hpb_f : P c := hPb (by norm_num)
        refine ⟨by omega, ?_⟩
        left
        have he_g : c = z := by omega
        exact he_g ▸ hpb_f
      ·
        have hpb_f : P c := hPb (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : c = m' := hPuniq _ _ hpb_f hpj_f
        exfalso
        omega
      ·
        have hpb_f : P c := hPb (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : c = m' := hPuniq _ _ hpb_f hpj_f
        exfalso
        omega
    ·
      rcases hdj with rfl | rfl | rfl
      ·
        have hpb_f : P c := hPb (by norm_num)
        exfalso
        omega
      ·
        have hpb_f : P c := hPb (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : c = m' := hPuniq _ _ hpb_f hpj_f
        exfalso
        omega
      ·
        have hpb_f : P c := hPb (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : c = m' := hPuniq _ _ hpb_f hpj_f
        exfalso
        omega
  ·
    rcases hdb with rfl | rfl | rfl
    ·
      rcases hdj with rfl | rfl | rfl
      ·
        have hpa_f : P z := hPa (by norm_num)
        exfalso
        omega
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : z = m' := hPuniq _ _ hpa_f hpj_f
        exfalso
        omega
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : z = m' := hPuniq _ _ hpa_f hpj_f
        exfalso
        omega
    ·
      rcases hdj with rfl | rfl | rfl
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpb_f : P c := hPb (by norm_num)
        have he_0_1 : z = c := hPuniq _ _ hpa_f hpb_f
        refine ⟨by omega, ?_⟩
        left
        have he_g : z = z := by omega
        exact he_g ▸ hpa_f
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpb_f : P c := hPb (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : z = c := hPuniq _ _ hpa_f hpb_f
        have he_0_2 : z = m' := hPuniq _ _ hpa_f hpj_f
        have he_1_2 : c = m' := hPuniq _ _ hpb_f hpj_f
        exfalso
        omega
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpb_f : P c := hPb (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : z = c := hPuniq _ _ hpa_f hpb_f
        have he_0_2 : z = m' := hPuniq _ _ hpa_f hpj_f
        have he_1_2 : c = m' := hPuniq _ _ hpb_f hpj_f
        exfalso
        omega
    ·
      rcases hdj with rfl | rfl | rfl
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpb_f : P c := hPb (by norm_num)
        have he_0_1 : z = c := hPuniq _ _ hpa_f hpb_f
        exfalso
        omega
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpb_f : P c := hPb (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : z = c := hPuniq _ _ hpa_f hpb_f
        have he_0_2 : z = m' := hPuniq _ _ hpa_f hpj_f
        have he_1_2 : c = m' := hPuniq _ _ hpb_f hpj_f
        exfalso
        omega
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpb_f : P c := hPb (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : z = c := hPuniq _ _ hpa_f hpb_f
        have he_0_2 : z = m' := hPuniq _ _ hpa_f hpj_f
        have he_1_2 : c = m' := hPuniq _ _ hpb_f hpj_f
        exfalso
        omega
  ·
    rcases hdb with rfl | rfl | rfl
    ·
      rcases hdj with rfl | rfl | rfl
      ·
        have hpa_f : P z := hPa (by norm_num)
        exfalso
        omega
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : z = m' := hPuniq _ _ hpa_f hpj_f
        exfalso
        omega
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : z = m' := hPuniq _ _ hpa_f hpj_f
        exfalso
        omega
    ·
      rcases hdj with rfl | rfl | rfl
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpb_f : P c := hPb (by norm_num)
        have he_0_1 : z = c := hPuniq _ _ hpa_f hpb_f
        refine ⟨by omega, ?_⟩
        left
        have he_g : z = z := by omega
        exact he_g ▸ hpa_f
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpb_f : P c := hPb (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : z = c := hPuniq _ _ hpa_f hpb_f
        have he_0_2 : z = m' := hPuniq _ _ hpa_f hpj_f
        have he_1_2 : c = m' := hPuniq _ _ hpb_f hpj_f
        exfalso
        omega
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpb_f : P c := hPb (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : z = c := hPuniq _ _ hpa_f hpb_f
        have he_0_2 : z = m' := hPuniq _ _ hpa_f hpj_f
        have he_1_2 : c = m' := hPuniq _ _ hpb_f hpj_f
        exfalso
        omega
    ·
      rcases hdj with rfl | rfl | rfl
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpb_f : P c := hPb (by norm_num)
        have he_0_1 : z = c := hPuniq _ _ hpa_f hpb_f
        exfalso
        omega
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpb_f : P c := hPb (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : z = c := hPuniq _ _ hpa_f hpb_f
        have he_0_2 : z = m' := hPuniq _ _ hpa_f hpj_f
        have he_1_2 : c = m' := hPuniq _ _ hpb_f hpj_f
        exfalso
        omega
      ·
        have hpa_f : P z := hPa (by norm_num)
        have hpb_f : P c := hPb (by norm_num)
        have hpj_f : P m' := hPJ (by norm_num)
        have he_0_1 : z = c := hPuniq _ _ hpa_f hpb_f
        have he_0_2 : z = m' := hPuniq _ _ hpa_f hpj_f
        have he_1_2 : c = m' := hPuniq _ _ hpb_f hpj_f
        exfalso
        omega

end TetrominoDeposition.Exchange.PriceIdentity
