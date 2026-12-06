-- Prove2me | Theorems.hex_de.hex_85.Thm_GlobalTheory_Cartier_SecAdd_mul_le_sections_add
-- name    : GlobalTheory.Cartier.SecAdd.mul_le_sections_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:14:55.464767+00:00
-- url     : https://prove2.me/theorems/de853a07-c9a4-5621-9c4a-0148e7572e6a
-- title:
--   Sec Add: mul le sections add
-- statement:
--   The Sec Add construction uses the mul le sections add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsAddDivisor.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsAddDivisor.lean#L12-L15

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsLocallyGeneratedAffineStatement
import Definitions.hex_ef.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsAddDivisor
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
set_option autoImplicit false
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Cartier.SecAdd
variable {X : Scheme.{0}} [IsIntegral X]

theorem GlobalTheory.Cartier.SecAdd.mul_le_sections_add (D E : CartierDiv X) :
    D.sections * E.sections ≤ (D + E).sections := by sorry
