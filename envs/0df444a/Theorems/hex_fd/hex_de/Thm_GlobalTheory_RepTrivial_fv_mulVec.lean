-- Prove2me | Theorems.hex_fd.hex_de.Thm_GlobalTheory_RepTrivial_fv_mulVec
-- name    : GlobalTheory.RepTrivial.fv_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:08:46.668716+00:00
-- url     : https://prove2.me/theorems/fdde8ed5-6cf4-5f9f-bac4-6b09c14607d3
-- title:
--   Rep Trivial: fv mul Vec
-- statement:
--   The Rep Trivial construction uses the fv mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ProjectiveOfFg.lean#L220-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ProjectiveOfFg.lean#L220-L224

import Mathlib
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_ca.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftHermitianIsometryModLevelSelfDualStatement
import Definitions.hex_6a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimesStatement
import Definitions.hex_25.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitant
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionFractionalIdealDivisibleEqZero
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjectiveOfFg
import Theorems.hex_e1.hex_d9.Thm_GlobalTheory_AdLat_Model_fv_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.AdLat Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open scoped TensorProduct Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.RepTrivial
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]
variable (F : Type) {K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem GlobalTheory.RepTrivial.fv_mulVec (γ : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    fv F (γ *ᵥ v) = GlobalTheory.UnRep.fm F γ *ᵥ fv F v := by sorry
