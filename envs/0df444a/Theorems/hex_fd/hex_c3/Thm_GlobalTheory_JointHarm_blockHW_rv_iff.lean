-- Prove2me | Theorems.hex_fd.hex_c3.Thm_GlobalTheory_JointHarm_blockHW_rv_iff
-- name    : GlobalTheory.JointHarm.blockHW_rv_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:55.529856+00:00
-- url     : https://prove2.me/theorems/fdc3cd06-fde4-5d61-9ba6-5e6f82f49f0a
-- title:
--   Joint Harm: block HW rv iff
-- statement:
--   The Joint Harm construction uses the block HW rv iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsSubOfDisjoint.lean#L204-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AbsSubOfDisjoint.lean#L204-L217

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Definitions.hex_fd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulMinorPoly
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowColWeightsAgree
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
import Definitions.hex_13.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthAddLeOfDisjoint
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}

theorem GlobalTheory.JointHarm.blockHW_rv_iff {σ : Type} {m n : ℕ} (z : Fin m × Fin n → σ) (β : ℕ → ℕ)
    (P : MvPolynomial σ ℂ) : BlockHW (rv z) β P ↔
      (∀ a b : Fin m, a < b → rowOp ℂ z b a P = 0) ∧ (∀ a b : Fin n, a < b → colOp ℂ z b a P = 0) ∧
      (∀ a : Fin m, rowOp ℂ z a a P = (β a.rev : ℂ) • P) ∧
        ∀ a : Fin n, colOp ℂ z a a P = (β a.rev : ℂ) • P := by sorry
