-- Prove2me | Theorems.hex_ef.hex_db.Thm_Formalism_ELL_FormalGroupPointsSubgroup_sub_le
-- name    : Formalism.ELL.FormalGroupPointsSubgroup.sub_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:32:52.374818+00:00
-- url     : https://prove2.me/theorems/efdb67c6-fbbc-44d6-bc9b-facdb30c4eef
-- title:
--   Formal Group Points Subgroup: sub le
-- statement:
--   The Formal Group Points Subgroup construction uses the sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/FormalGroupPointsSubgroupHolds.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/FormalGroupPointsSubgroupHolds.lean#L17-L19

import Mathlib
import Definitions.hex_86.hex_d3.Def_Formalism_EllipticTorsion_FormalGroupPointsTorsionFree
import Definitions.hex_4f.hex_79.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_FormalGroupPointsSubgroupHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open Formalism Formalism.ELL Formalism.ELL.FormalGroupPointsSubgroup
open WeierstrassCurve Polynomial
variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem Formalism.ELL.FormalGroupPointsSubgroup.sub_le {a b : K} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := by sorry
