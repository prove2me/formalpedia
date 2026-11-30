-- Prove2me | Theorems.hex_e3.hex_42.Thm_Formalism_RepresentationBoundsCohomology_N2_aH_le_eWA
-- name    : Formalism.RepresentationBoundsCohomology.N2.aH_le_eWA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:33:48.741815+00:00
-- url     : https://prove2.me/theorems/e34209f4-f899-4ed0-be58-74cbb1bd3a67
-- title:
--   N2: a H le e WA
-- statement:
--   The N2 construction uses the a H le e WA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/UnitLemmaCaseALevelZero.lean#L10-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/UnitLemmaCaseALevelZero.lean#L10-L45

import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
import Definitions.hex_a9.hex_d3.Def_Formalism_ResultantValuation_ResultantAdjugateProofs_Window
import Definitions.hex_a3.hex_f6.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_UnitLemmaCaseALevelZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial

theorem Formalism.RepresentationBoundsCohomology.N2.aH_le_eWA (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (H : ℕ) :
    (H + (ℓ - 2)) / (ℓ - 1) + padicValNat ℓ ((H + (ℓ - 2)) / (ℓ - 1)).factorial ≤ eWA ℓ H := by sorry
