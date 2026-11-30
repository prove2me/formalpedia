-- Prove2me | Theorems.hex_e9.hex_1d.Thm_LevelTowerAlt_rank_exact
-- name    : LevelTowerAlt.rank_exact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:26.791706+00:00
-- url     : https://prove2.me/theorems/e91dd319-2ef7-5a39-8c8d-688530758583
-- title:
--   Level Tower Alt: rank exact
-- statement:
--   The Level Tower Alt construction uses the rank exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/CommGroupMulMulEqMulInvMulMulMul.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/CommGroupMulMulEqMulInvMulMulMul.lean#L50-L56

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_3e.hex_1d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_CommGroupMulMulEqMulInvMulMulMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open LevelTowerAlt

theorem LevelTowerAlt.rank_exact {R A B C : Type} [CommRing R] [IsDomain R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] [Module.Finite R B] (f : A →ₗ[R] B) (h : B →ₗ[R] C)
    (hf : Function.Injective f) (hh : Function.Surjective h) (he : LinearMap.range f = LinearMap.ker h) :
    Module.finrank R C + Module.finrank R A = Module.finrank R B := by sorry
