-- Prove2me | Theorems.hex_e5.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_span_bijective_first_basis_5f61b3e83f7f
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_span_bijective_first_basis_5f61b3e83f7f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:54:20.668752+00:00
-- url     : https://prove2.me/theorems/e5e94929-ee22-47ff-9430-165db749be49
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles quotient span bijective first basis 5f61b3e83f7f: P2 M Ground Theory Heights  Heights Flag Bundles quotient span bijective first basis 5f61b3e83f7f
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles quotient span bijective first basis 5f61b3e83f7f construction uses the P2 M Ground Theory Heights  Heights Flag Bundles quotient span bijective first basis 5f61b3e83f7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSectionLocalEquation.lean#L32-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSectionLocalEquation.lean#L32-L53

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_73.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSectionLocalEquation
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
open Submodule

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_span_bijective_first_basis_5f61b3e83f7f {R : Type} [CommRing R] (v : Fin 2 → R) (hv : v 1 = 1) :
    Function.Bijective (fun r : R => r • (span R {v}).mkQ (eps R 0)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«quotient_span_bijective_first_basis» := P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_span_bijective_first_basis_5f61b3e83f7f
