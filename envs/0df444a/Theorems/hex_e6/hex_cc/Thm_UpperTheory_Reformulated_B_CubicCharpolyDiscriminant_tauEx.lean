-- Prove2me | Theorems.hex_e6.hex_cc.Thm_UpperTheory_Reformulated_B_CubicCharpolyDiscriminant_tauEx
-- name    : UpperTheory.Reformulated.B.CubicCharpolyDiscriminant.tauEx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:21:10.602967+00:00
-- url     : https://prove2.me/theorems/e6cc747e-d6d6-5aea-9fb6-0871fc02916d
-- title:
--   Cubic Charpoly Discriminant: tau Ex
-- statement:
--   The Cubic Charpoly Discriminant construction uses the tau Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CubicCharpolyDiscriminant.lean#L81-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CubicCharpolyDiscriminant.lean#L81-L112

import Mathlib
import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_f6.hex_38.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CubicCharpolyDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob

theorem UpperTheory.Reformulated.B.CubicCharpolyDiscriminant.tauEx :
    UpperTheory.V.Z.Sym.Glob.TauEx := by sorry
