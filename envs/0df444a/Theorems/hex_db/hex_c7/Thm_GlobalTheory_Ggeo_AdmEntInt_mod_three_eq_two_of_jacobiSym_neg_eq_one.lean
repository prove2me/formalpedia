-- Prove2me | Theorems.hex_db.hex_c7.Thm_GlobalTheory_Ggeo_AdmEntInt_mod_three_eq_two_of_jacobiSym_neg_eq_one
-- name    : GlobalTheory.Ggeo.AdmEntInt.mod_three_eq_two_of_jacobiSym_neg_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:45:22.991566+00:00
-- url     : https://prove2.me/theorems/dbc75660-7df3-558a-95cf-884c47f601a7
-- title:
--   Adm Ent Int: mod three eq two of jacobi Sym neg eq one
-- statement:
--   The Adm Ent Int construction uses the mod three eq two of jacobi Sym neg eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelDatumEntriesIntegralAwayFromD.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelDatumEntriesIntegralAwayFromD.lean#L14-L21

import Mathlib
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CombOfTied
import Definitions.hex_7d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralJetsRealPlaceLocalBasesStatement
import Definitions.hex_63.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralJetsNormalisedThetaCombinationsAwayDStatement
import Definitions.hex_d7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KvalGeZeroOfIntegralJetsStatement
import Definitions.hex_7a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDatumEntriesIntegralAwayFromD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Classical
open GlobalTheory GlobalTheory.Ggeo GlobalTheory.Ggeo.AdmEntInt

theorem GlobalTheory.Ggeo.AdmEntInt.mod_three_eq_two_of_jacobiSym_neg_eq_one (d : ℕ) (h : jacobiSym (-(d : ℤ)) 3 = 1) : d % 3 = 2 := by sorry
