-- Prove2me | Theorems.hex_ef.hex_b4.Thm_GlobalTheory_T_kummerReductionChernDefect_restrict
-- name    : GlobalTheory.T.kummerReductionChernDefect_restrict
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T01:44:40.741634+00:00
-- url     : https://prove2.me/theorems/efb45e31-1aa0-51b3-809e-fd93297f151f
-- title:
--   T: kummer Reduction Chern Defect restrict
-- statement:
--   The T construction uses the kummer Reduction Chern Defect restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerReductionChernDefectRestrictStatement.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerReductionChernDefectRestrictStatement.lean#L11-L15

import Mathlib
import Definitions.hex_77.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerReductionChernDefectRestrict
import Definitions.hex_89.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CorrFamAddTwo
import Definitions.hex_75.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientReductionFirstChernClassTateTwistAltI
import Definitions.hex_b4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerReductionChernDefectRestrictionStatement
import Definitions.hex_44.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerReductionChernDefectEqOfPowEqStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_67.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerReductionChernDefectRestrictStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kummerReductionChernDefect_restrict : ∀ (Q q : ℕ) [NeZero Q], q ∣ Q → ∀ (U : Scheme.{0}) (u : (Γ(U, ⊤))ˣ), IsUnit (Q : Γ(U, ⊤)) → ∀ (V : Scheme.{0}) (g : V ⟶ U) (v : (Γ(V, ⊤))ˣ), v ^ Q = Units.map g.appTop.hom.toMonoidHom u → Sec.res g (GlobalTheory.EtC.RedChern.defectSec Q q U u) = GlobalTheory.EtC.RedChern.defect Q q V v := by sorry
