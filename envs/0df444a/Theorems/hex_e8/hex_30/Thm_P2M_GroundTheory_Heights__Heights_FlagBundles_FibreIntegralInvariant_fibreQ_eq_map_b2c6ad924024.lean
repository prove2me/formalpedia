-- Prove2me | Theorems.hex_e8.hex_30.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_fibreQ_eq_map_b2c6ad924024
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_fibreQ_eq_map_b2c6ad924024
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:42:00.12508+00:00
-- url     : https://prove2.me/theorems/e830fc92-5baf-4944-a76a-d00a8fcb3706
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant fibre Q eq map b2c6ad924024: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant fibre Q eq map b2c6ad92
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant fibre Q eq map b2c6ad924024 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant fibre Q eq map b2c6ad924024 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L170-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L170-L176

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreIntegralInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory
open scoped InnerProductSpace Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_fibreQ_eq_map_b2c6ad924024 (k : ℕ) : fibreQ k = mapAlgHom (ContinuousMap.coeFnAlgHom (R := ℝ))
    (aeval (fun r : Fin 2 => ∑ i : Fin 3, X i * C (coordC r i)) (gMixed k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreIntegralInvariant».«fibreQ_eq_map» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_fibreQ_eq_map_b2c6ad924024
