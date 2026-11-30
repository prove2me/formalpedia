-- Prove2me | Theorems.hex_ff.hex_2b.Thm_Formalism_RepresentationBoundsCohomology_N2_SumVal_one_lt_cast
-- name    : Formalism.RepresentationBoundsCohomology.N2.SumVal.one_lt_cast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:42:04.650402+00:00
-- url     : https://prove2.me/theorems/ff2b238c-69e3-521d-b5cb-47d31ef73677
-- title:
--   Sum Val: one lt cast
-- statement:
--   The Sum Val construction uses the one lt cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SumVal.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SumVal.lean#L30-L31

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_be.hex_1e.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SumVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2 Formalism.RepresentationBoundsCohomology.N2.SumVal
open Finset
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem Formalism.RepresentationBoundsCohomology.N2.SumVal.one_lt_cast : (1 : ℝ) < (ℓ : ℝ) := by sorry
