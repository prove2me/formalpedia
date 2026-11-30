-- Prove2me | Theorems.hex_fd.hex_f4.Thm_GlobalTheory_FourCopies_blocks_apply
-- name    : GlobalTheory.FourCopies.blocks_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:41:37.314876+00:00
-- url     : https://prove2.me/theorems/fdf4de2f-0c7d-5156-83be-eb296d65d392
-- title:
--   Four Copies: blocks apply
-- statement:
--   The Four Copies construction uses the blocks apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ImaginaryQuadraticFieldStructure.lean#L124-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ImaginaryQuadraticFieldStructure.lean#L124-L125

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_02.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthonormalTransitionDetMulConjEqOne
import Definitions.hex_c0.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RatOfImEqZero
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImaginaryQuadraticFieldStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.FourCopies
variable (D : D7)

theorem GlobalTheory.FourCopies.blocks_apply {N N' : ℕ} (c : Fin 4 → ℚ) (v : Matrix (Fin N') (Fin N) D.host.E) (i j) :
    blocks D c v i j = (c (cols N j).1 : D.host.E) * v i (cols N j).2 := by sorry
