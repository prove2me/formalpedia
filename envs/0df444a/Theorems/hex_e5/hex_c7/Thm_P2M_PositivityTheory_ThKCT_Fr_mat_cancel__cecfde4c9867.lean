-- Prove2me | Theorems.hex_e5.hex_c7.Thm_P2M_PositivityTheory_ThKCT_Fr_mat_cancel__cecfde4c9867
-- name    : P2M_PositivityTheory_ThKCT_Fr_mat_cancel__cecfde4c9867
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:24:12.432683+00:00
-- url     : https://prove2.me/theorems/e5c78229-65b7-5702-b8c8-4d902f14471c
-- title:
--   P2 M Positivity Theory Th KCT Fr mat cancel  cecfde4c9867: P2 M Positivity Theory Th KCT Fr mat cancel  cecfde4c9867
-- statement:
--   The P2 M Positivity Theory Th KCT Fr mat cancel  cecfde4c9867 construction uses the P2 M Positivity Theory Th KCT Fr mat cancel  cecfde4c9867 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/MatCancel.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/MatCancel.lean#L98-L99

import Definitions.hex_e2.hex_a1.Def_Development_WeilBound_ThetaLifts_SmallCones_ColsOfMul
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_ab.hex_a0.Thm_PositivityTheory_ThKG_Tow_Levi_cA_cA
import Theorems.hex_b0.hex_ef.Thm_PositivityTheory_ThKG_Tow_Levi_exists_UA
import Theorems.hex_cf.hex_45.Thm_PositivityTheory_ThKG_Tow_Levi_sig_sig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Fr
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKG.Tow.Levi (sig_sig cA_cA exists_UA)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}
variable {ε : E} {A' : Matrix (Fin n₁ ⊕ Fin 2) (Fin n) E}

theorem P2M_PositivityTheory_ThKCT_Fr_mat_cancel__cecfde4c9867 {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) (z : Fin n → AE F E) : mat g *ᵥ (mat g⁻¹ *ᵥ z) = z := by sorry

alias «PositivityTheory».«ThKCT».«Fr».«mat_cancel'» := P2M_PositivityTheory_ThKCT_Fr_mat_cancel__cecfde4c9867
