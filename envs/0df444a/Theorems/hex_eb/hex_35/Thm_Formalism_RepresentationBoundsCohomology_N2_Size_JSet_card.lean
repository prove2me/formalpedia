-- Prove2me | Theorems.hex_eb.hex_35.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_JSet_card
-- name    : Formalism.RepresentationBoundsCohomology.N2.Size.JSet_card
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:03:51.471917+00:00
-- url     : https://prove2.me/theorems/eb3590ab-d45d-4d46-821f-3b508455e2f9
-- title:
--   Size: JSet card
-- statement:
--   The Size construction uses the JSet card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SizeBoundSecondCase.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/SizeBoundSecondCase.lean#L18-L24

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_c8.hex_7d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SizeBoundSecondCase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2 Formalism.RepresentationBoundsCohomology.N2.Size
open Finset

theorem Formalism.RepresentationBoundsCohomology.N2.Size.JSet_card (M h : ℕ) (jumps : Finset ℤ) (hj : ∀ a ∈ jumps, -(M : ℤ) ≤ a ∧ a ≤ h) :
    (JSet jumps M).card ≤ h + 2 * M := by sorry
