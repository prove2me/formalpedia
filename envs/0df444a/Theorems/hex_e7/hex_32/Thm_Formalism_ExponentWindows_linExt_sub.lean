-- Prove2me | Theorems.hex_e7.hex_32.Thm_Formalism_ExponentWindows_linExt_sub
-- name    : Formalism.ExponentWindows.linExt_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:31:31.536089+00:00
-- url     : https://prove2.me/theorems/e732abcf-3fb1-4662-a80b-34d9e3222b66
-- title:
--   Exponent Windows: lin Ext sub
-- statement:
--   The Exponent Windows construction uses the lin Ext sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L250-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L250-L252

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}

theorem Formalism.ExponentWindows.linExt_sub (g₁ g₂ : (Fin r → O) →ₗ[O] O) (u : Fin r → PowerSeries O) :
    linExt (g₁ - g₂) u = linExt g₁ u - linExt g₂ u := by sorry
