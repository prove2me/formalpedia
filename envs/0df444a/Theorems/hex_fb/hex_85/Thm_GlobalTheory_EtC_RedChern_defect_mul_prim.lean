-- Prove2me | Theorems.hex_fb.hex_85.Thm_GlobalTheory_EtC_RedChern_defect_mul_prim
-- name    : GlobalTheory.EtC.RedChern.defect_mul_prim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T01:28:04.912549+00:00
-- url     : https://prove2.me/theorems/fb856767-6ff5-4c77-93b9-2c62465ae533
-- title:
--   Red Chern: defect mul prim
-- statement:
--   The Red Chern construction uses the defect mul prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerReductionChernDefectEqOfPowEq.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerReductionChernDefectEqOfPowEq.lean#L14-L27

import Mathlib
import Definitions.hex_89.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CorrFamAddTwo
import Definitions.hex_75.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientReductionFirstChernClassTateTwistAltI
import Definitions.hex_b4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerReductionChernDefectRestrictionStatement
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplittingStatement
import Definitions.hex_05.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistReductionResolutionMapGeneratorStatement
import Definitions.hex_9b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdPropertiesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerReductionChernDefectEqOfPowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RedChern

theorem GlobalTheory.EtC.RedChern.defect_mul_prim (Q q : ℕ) [NeZero Q] (hqQ : q ∣ Q) (U : Scheme.{0}) (ζ : Prim Q Γ(U, ⊤))
    (v w : (Γ(U, ⊤))ˣ) (h : (w : Γ(U, ⊤)) = ζ.1 * v) : defect Q q U w = defect Q q U v := by sorry
