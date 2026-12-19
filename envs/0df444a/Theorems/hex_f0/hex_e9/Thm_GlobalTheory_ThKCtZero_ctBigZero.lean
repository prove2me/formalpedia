-- Prove2me | Theorems.hex_f0.hex_e9.Thm_GlobalTheory_ThKCtZero_ctBigZero
-- name    : GlobalTheory.ThKCtZero.ctBigZero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T23:23:51.405564+00:00
-- url     : https://prove2.me/theorems/f0e9ed1f-c993-5396-a619-62454fe3c7ac
-- title:
--   Th KCt Zero: ct Big Zero
-- statement:
--   The Th KCt Zero construction uses the ct Big Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermsVanish.lean#L21-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermsVanish.lean#L21-L50

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitFunctionsAdaptedPlaneStatement
import Definitions.hex_7c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenThetaTorusStatement
import Definitions.hex_9b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBConstantTermThetaLiftStatement
import Definitions.hex_dc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBExistsNonzeroConstantStatement
import Definitions.hex_27.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBExistsNonzeroCoefficientStatement
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenThetaTorusStatement
import Definitions.hex_f9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAConstantTermThetaLiftStatement
import Definitions.hex_41.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAExistsNonzeroConstantStatement
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAExistsNonzeroCoefficientStatement
import Definitions.hex_dc.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermsVanish
import Theorems.hex_3a.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_kp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThKCtZero

theorem GlobalTheory.ThKCtZero.ctBigZero (kp : GlobalTheory.ThK.KP) : GlobalTheory.ThK.CTBigZero := by sorry
