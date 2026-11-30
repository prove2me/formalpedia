-- Prove2me | Theorems.hex_e3.hex_02.Thm_Formalism_ExponentWindows_map_prod_unitDist
-- name    : Formalism.ExponentWindows.map_prod_unitDist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:03:16.168074+00:00
-- url     : https://prove2.me/theorems/e302b00b-2662-428c-ab2d-49792227a8ce
-- title:
--   Exponent Windows: map prod unit Dist
-- statement:
--   The Exponent Windows construction uses the map prod unit Dist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/DUConst.lean#L34-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/DUConst.lean#L34-L48

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_53.hex_4d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DUConst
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
variable {O : Type} [CommRing O] [IsDomain O]

theorem Formalism.ExponentWindows.map_prod_unitDist (ϖ : O) (p : ℕ → PowerSeries O) (dg b : ℕ → ℕ) (I : Finset ℕ)
    (hp : ∀ s ∈ I, UnitDist ϖ (dg s) (p s)) :
    ∃ U : PowerSeries (O ⧸ Ideal.span {ϖ}), IsUnit U ∧
      PowerSeries.map (Ideal.Quotient.mk (Ideal.span {ϖ})) (∏ s ∈ I, p s ^ b s) =
        U * X ^ (∑ s ∈ I, b s * dg s) := by sorry
