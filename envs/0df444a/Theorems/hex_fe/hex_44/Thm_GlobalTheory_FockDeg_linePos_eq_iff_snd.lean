-- Prove2me | Theorems.hex_fe.hex_44.Thm_GlobalTheory_FockDeg_linePos_eq_iff_snd
-- name    : GlobalTheory.FockDeg.linePos_eq_iff_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T10:06:24.214926+00:00
-- url     : https://prove2.me/theorems/fe4456a1-7a2e-493b-a847-86872838b95b
-- title:
--   Fock Deg: line Pos eq iff snd
-- statement:
--   The Fock Deg construction uses the line Pos eq iff snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineMatrixKroneckerLeftFactorEqZeroOfIsPC.lean#L283-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LineMatrixKroneckerLeftFactorEqZeroOfIsPC.lean#L283-L285

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
variable {p q r s : ℕ}

theorem GlobalTheory.FockDeg.linePos_eq_iff_snd (a : Ix p q) (c d : Ix r s) :
    linePos ((a, c) : Ln p q r s) = linePos ((a, d) : Ln p q r s) ↔ sameBlock c d := by sorry
