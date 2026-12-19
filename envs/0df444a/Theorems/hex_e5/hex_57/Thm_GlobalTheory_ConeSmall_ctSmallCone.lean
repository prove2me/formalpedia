-- Prove2me | Theorems.hex_e5.hex_57.Thm_GlobalTheory_ConeSmall_ctSmallCone
-- name    : GlobalTheory.ConeSmall.ctSmallCone
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T17:18:33.186144+00:00
-- url     : https://prove2.me/theorems/e55742cc-1918-5d74-9956-dcbf4fb60cbc
-- title:
--   Cone Small: ct Small Cone
-- statement:
--   The Cone Small construction uses the ct Small Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallConstantTermCone.lean#L20-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallConstantTermCone.lean#L20-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_50.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinAtMinusRhoStatement
import Definitions.hex_10.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenIntegralStabilizerStatement
import Definitions.hex_79.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenIntegralHaarStatement
import Definitions.hex_02.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenIntegralMeasureStatement
import Definitions.hex_6d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitExistenceStatement
import Definitions.hex_c5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallConstantTermCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ConeSmall

theorem GlobalTheory.ConeSmall.ctSmallCone : GlobalTheory.ThK.KP → GlobalTheory.ThK.CTSmallCone := by sorry
