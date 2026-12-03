-- Prove2me | Theorems.hex_db.hex_f6.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restSI_proved
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.restSI_proved
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:22:14.428621+00:00
-- url     : https://prove2.me/theorems/dbf621f0-ac52-5ad3-a6bd-97f09fd10374
-- title:
--   Symmetric Form Blocks: rest SI proved
-- statement:
--   The Symmetric Form Blocks construction uses the rest SI proved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LowerBoundInitialMultiplicity.lean#L76-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LowerBoundInitialMultiplicity.lean#L76-L152

import Definitions.hex_5a.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_UTopVal
import Definitions.hex_a2.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LowerBoundInitialMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
variable (hS : SegFacts C0 CE1 CE2 X)
include hS

theorem Formalism.MainNotions.G.SymmetricFormBlocks.restSI_proved (hFree : RestFree C0 CE1 CE2 X) : RestSI (C0 := C0) (CE1 := CE1) (CE2 := CE2) (X := X) := by sorry
