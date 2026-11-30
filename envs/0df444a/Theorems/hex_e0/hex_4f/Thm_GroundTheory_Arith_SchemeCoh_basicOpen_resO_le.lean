-- Prove2me | Theorems.hex_e0.hex_4f.Thm_GroundTheory_Arith_SchemeCoh_basicOpen_resO_le
-- name    : GroundTheory.Arith.SchemeCoh.basicOpen_resO_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:10:35.461925+00:00
-- url     : https://prove2.me/theorems/e04f66a9-5894-44f1-8b8c-77d3dfb15875
-- title:
--   Scheme Coh: basic Open res O le
-- statement:
--   The Scheme Coh construction uses the basic Open res O le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/QcqsPushforward.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/QcqsPushforward.lean#L32-L35

import Mathlib
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Definitions.hex_f1.hex_ea.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_QcqsPushforward
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {Y : Scheme.{u}} (G : Y.Modules)
variable [G.IsQuasicoherent]

theorem GroundTheory.Arith.SchemeCoh.basicOpen_resO_le {U W : Y.Opens} (hWU : W ≤ U) (h : Γ(Y, U)) :
    Y.basicOpen (resO hWU h) ≤ Y.basicOpen h := by sorry
