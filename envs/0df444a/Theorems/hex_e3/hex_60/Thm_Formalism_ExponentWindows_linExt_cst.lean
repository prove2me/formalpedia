-- Prove2me | Theorems.hex_e3.hex_60.Thm_Formalism_ExponentWindows_linExt_cst
-- name    : Formalism.ExponentWindows.linExt_cst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:30:38.979798+00:00
-- url     : https://prove2.me/theorems/e36080d7-3471-426a-add3-97173ea3f115
-- title:
--   Exponent Windows: lin Ext cst
-- statement:
--   The Exponent Windows construction uses the lin Ext cst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L230-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L230-L239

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

theorem Formalism.ExponentWindows.linExt_cst (g : (Fin r → O) →ₗ[O] O) (v : Fin r → O) : linExt g (cst v) = C (g v) := by sorry
