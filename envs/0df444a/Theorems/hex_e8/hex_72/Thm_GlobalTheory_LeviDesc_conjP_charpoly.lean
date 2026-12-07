-- Prove2me | Theorems.hex_e8.hex_72.Thm_GlobalTheory_LeviDesc_conjP_charpoly
-- name    : GlobalTheory.LeviDesc.conjP_charpoly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:38.659543+00:00
-- url     : https://prove2.me/theorems/e872a21c-2e2d-53bf-8b95-a221d811dc1b
-- title:
--   Levi Desc: conj P charpoly
-- statement:
--   The Levi Desc construction uses the conj P charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralLeviConstantTerm.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralLeviConstantTerm.lean#L140-L142

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_e9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralEqClosedSubgroupConjAverageStatement
import Definitions.hex_81.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralParabolicUnfoldLeviStatement
import Definitions.hex_76.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUpperParabolicMulIntegralGLStatement
import Definitions.hex_18.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerBlockLeParabolicStatement
import Definitions.hex_37.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentConjLeviEqBlockUpperTwistedSylvesterStatement
import Definitions.hex_09.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedMatrixIntegralCompLinearEquivDetStatement
import Definitions.hex_98.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistedSylvesterSqMulDetPowEqResultantSqStatement
import Definitions.hex_76.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjAverageUnipotentLocallyConstantCompactSupporStatement
import Definitions.hex_b8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResultantNeZeroOfSeparableMulStatement
import Definitions.hex_7d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralLeviConstantTerm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LeviDesc

theorem GlobalTheory.LeviDesc.conjP_charpoly {k : Type} [Field k] {a : ℕ} (g m : GL (Fin a) k) : (g⁻¹ * m * g).val.charpoly = m.val.charpoly := by sorry
