-- Prove2me | Theorems.hex_fe.hex_32.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_degree_le_of_le_of_rank_eq_88525c8fefc7
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_degree_le_of_le_of_rank_eq_88525c8fefc7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:16:30.373488+00:00
-- url     : https://prove2.me/theorems/fe325289-48a8-5590-b5c2-c78ca03b5dfe
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration degree le of le of rank eq 88525c8fefc7: P2 M Ground Theory Heights  Heights Canonical Filtration degree le of le of rank eq 88525c8fefc7
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration degree le of le of rank eq 88525c8fefc7 construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration degree le of le of rank eq 88525c8fefc7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L88-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L88-L119

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_degree_le_of_le_of_rank_eq_88525c8fefc7 {G S : Submodule (𝓞 K) E.carrier} (hGS : G ≤ S)
    (hr : E.rank G = E.rank S) : E.degree G ≤ E.degree S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«degree_le_of_le_of_rank_eq» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_degree_le_of_le_of_rank_eq_88525c8fefc7
