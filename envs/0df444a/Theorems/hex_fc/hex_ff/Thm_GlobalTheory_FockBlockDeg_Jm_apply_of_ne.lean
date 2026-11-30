-- Prove2me | Theorems.hex_fc.hex_ff.Thm_GlobalTheory_FockBlockDeg_Jm_apply_of_ne
-- name    : GlobalTheory.FockBlockDeg.Jm_apply_of_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:21:58.721136+00:00
-- url     : https://prove2.me/theorems/fcff9d23-1f9e-5d51-a943-db4db3a13fdb
-- title:
--   Fock Block Deg: Jm apply of ne
-- statement:
--   The Fock Block Deg construction uses the Jm apply of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreeOmActKronBlockDiagonalLe.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalDegreeOmActKronBlockDiagonalLe.lean#L10-L12

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_5e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeOmActKronBlockDiagonalLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockBlockDeg

theorem GlobalTheory.FockBlockDeg.Jm_apply_of_ne {r s : ℕ} {c e : Ix r s} (h : c ≠ e) : Jm r s c e = 0 := by sorry
