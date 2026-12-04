-- Prove2me | Theorems.hex_f6.hex_f8.Thm_GlobalTheory_CsdFromConj_op_thetaOp_phiEquiv
-- name    : GlobalTheory.CsdFromConj.op_thetaOp_phiEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:36:19.919943+00:00
-- url     : https://prove2.me/theorems/f6f8b5a3-cfac-5268-a5be-34c7c2fbef71
-- title:
--   Csd From Conj: op theta Op phi Equiv
-- statement:
--   The Csd From Conj construction uses the op theta Op phi Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsConjSelfDualOfInvTransposeIsoCmConj.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsConjSelfDualOfInvTransposeIsoCmConj.lean#L108-L114

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_b6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsConjSelfDualOfInvTransposeIsoCmConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.CsdFromConj
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}

theorem GlobalTheory.CsdFromConj.op_thetaOp_phiEquiv (π : CuspSub L a) (o : Op L a) (φ : π.V) :
    π.op (thetaOp o) (phiEquiv π φ) = phiEquiv π (π.op (conjOp (invTOp o)) φ) := by sorry
