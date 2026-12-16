-- Prove2me | Theorems.hex_fc.hex_41.Thm_GlobalTheory_ThK_CuspidalComponentGap_exists_gap
-- name    : GlobalTheory.ThK.CuspidalComponentGap.exists_gap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:44:36.10304+00:00
-- url     : https://prove2.me/theorems/fc41ba43-9137-535b-a700-8104ddee5d03
-- title:
--   Cuspidal Component Gap: exists gap
-- statement:
--   The Cuspidal Component Gap construction uses the exists gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolDataSoWittFrame.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolDataSoWittFrame.lean#L19-L27

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_d0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRationalFrameExpansionStatement
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSubquotientPrincipalSeriesStatement
import Definitions.hex_e5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesIrreducibleStatement
import Definitions.hex_27.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataSoWittFrame
import Theorems.hex_70.hex_db.Thm_Formalism_FN_SuccessiveMinima_exists_gap
import Theorems.hex_3f.hex_19.Thm_GlobalTheory_LaurentFinite_exists_gap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CuspidalComponentGap

theorem GlobalTheory.ThK.CuspidalComponentGap.exists_gap {r : ℕ} {S : Finset (Fin r)} (h : ¬ ∀ k ∈ S, ∀ i ≤ k, i ∈ S) :
    ∃ k ∈ S, ∃ i : Fin r, i < k ∧ ∀ j : Fin r, i ≤ j → j < k → j ∉ S := by sorry
