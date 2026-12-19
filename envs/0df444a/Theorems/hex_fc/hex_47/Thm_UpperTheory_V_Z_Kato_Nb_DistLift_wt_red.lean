-- Prove2me | Theorems.hex_fc.hex_47.Thm_UpperTheory_V_Z_Kato_Nb_DistLift_wt_red
-- name    : UpperTheory.V.Z.Kato.Nb.DistLift.wt_red
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T18:33:20.399204+00:00
-- url     : https://prove2.me/theorems/fc4759e0-0954-5444-9e07-6b8656559f55
-- title:
--   Dist Lift: wt red
-- statement:
--   The Dist Lift construction uses the wt red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/XiDist.lean#L241-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/XiDist.lean#L241-L265

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_57.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KmapComp
import Definitions.hex_c8.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_SCls
import Definitions.hex_67.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_XiDist
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix Classical
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.Kd.K4 UpperTheory.V.Z.Kato.Nb
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Nb UpperTheory.V.Z.Kato.Nb.DistLift
variable {l N M₀ : ℕ} [NeZero l] [NeZero N] [NeZero M₀] [NeZero (l * M₀)] [NeZero (N * M₀)] [NeZero (N * (l * M₀))]

theorem UpperTheory.V.Z.Kato.Nb.DistLift.wt_red [Fact l.Prime] {n : ℕ} (hl : l ^ n ∣ M₀) (h : N * M₀ ∣ N * (l * M₀)) (m : GL (Fin 2) (ZMod (N * (l * M₀))))
    (w : ℕ) (u : Fin 2 → ℤ_[l]) :
    (l : ℤ_[l]) ^ n ∣
      ((((Matrix.GeneralLinearGroup.det m)⁻¹ : (ZMod (N * (l * M₀)))ˣ) : ZMod (N * (l * M₀))).val : ℤ_[l]) *
        ((((m : Matrix (Fin 2) (Fin 2) (ZMod (N * (l * M₀)))) 0 0).val : ℤ_[l]) * u 0 +
          (((m : Matrix (Fin 2) (Fin 2) (ZMod (N * (l * M₀)))) 0 1).val : ℤ_[l]) * u 1) ^ w -
      ((((Matrix.GeneralLinearGroup.det (red h m))⁻¹ : (ZMod (N * M₀))ˣ) : ZMod (N * M₀)).val : ℤ_[l]) *
        ((((red h m : Matrix (Fin 2) (Fin 2) (ZMod (N * M₀))) 0 0).val : ℤ_[l]) * u 0 +
          (((red h m : Matrix (Fin 2) (Fin 2) (ZMod (N * M₀))) 0 1).val : ℤ_[l]) * u 1) ^ w := by sorry
