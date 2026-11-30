-- Prove2me | Theorems.hex_f3.hex_f2.Thm_UpperTheory_V_AlgebraTools_centraliser_rank
-- name    : UpperTheory.V.AlgebraTools.centraliser_rank
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:11.368706+00:00
-- url     : https://prove2.me/theorems/f3f21d8e-dcf6-58a1-9056-e0381cdaa092
-- title:
--   Algebra Tools: centraliser rank
-- statement:
--   The Algebra Tools construction uses the centraliser rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CentraliserRank.lean#L7-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CentraliserRank.lean#L7-L79

import Definitions.hex_29.hex_57.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagCoi
import Definitions.hex_97.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagNeZero
import Definitions.hex_08.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CoiConjSingle
import Definitions.hex_7c.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CentraliserRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct

theorem UpperTheory.V.AlgebraTools.centraliser_rank :
    ∀ {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → F) (P : Matrix ι ι F), Function.Injective a → P.charpoly = ∏ i, (X - C (a i)) → Module.finrank F (LinearMap.ker (LinearMap.mulLeft F P - LinearMap.mulRight F P)) = Fintype.card ι ∧ ∀ Y, P * Y = Y * P → ∃ q : F[X], Y = aeval P q := by sorry
