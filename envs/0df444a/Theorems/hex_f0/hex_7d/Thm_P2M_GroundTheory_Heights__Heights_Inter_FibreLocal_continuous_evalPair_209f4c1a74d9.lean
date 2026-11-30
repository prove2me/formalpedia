-- Prove2me | Theorems.hex_f0.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_continuous_evalPair_209f4c1a74d9
-- name    : P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_continuous_evalPair_209f4c1a74d9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:17:41.769774+00:00
-- url     : https://prove2.me/theorems/f07d51e5-9225-5ccc-91f1-9b0168f14bd8
-- title:
--   P2 M Ground Theory Heights  Heights Inter Fibre Local continuous eval Pair 209f4c1a74d9: P2 M Ground Theory Heights  Heights Inter Fibre Local continuous eval Pair 209f4c1a74d9
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Fibre Local continuous eval Pair 209f4c1a74d9 construction uses the P2 M Ground Theory Heights  Heights Inter Fibre Local continuous eval Pair 209f4c1a74d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreLocal.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreLocal.lean#L53-L60

import Mathlib
import Definitions.hex_f9.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaA
import Definitions.hex_eb.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaB
import Definitions.hex_c5.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Assembly
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_48.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.FibreLocal

theorem P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_continuous_evalPair_209f4c1a74d9 (g : MvPolynomial (Fin 2) ℝ) (u v : S2 × S2 → ℝ) (hu : Continuous u)
    (hv : Continuous v) : Continuous fun p => eval ![u p, v p] g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«FibreLocal».«continuous_evalPair» := P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_continuous_evalPair_209f4c1a74d9
