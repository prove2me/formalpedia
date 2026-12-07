-- Prove2me | Theorems.hex_ef.hex_5c.Thm_Formalism_MainNotions_Gaps_FR_fibreDim_eq
-- name    : Formalism.MainNotions.Gaps.FR.fibreDim_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:17:53.551896+00:00
-- url     : https://prove2.me/theorems/ef5cb754-53a1-50fd-8d22-b1e33fa2f4db
-- title:
--   FR: fibre Dim eq
-- statement:
--   The FR construction uses the fibre Dim eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/FibreRankGat.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/FibreRankGat.lean#L34-L37

import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
import Definitions.hex_46.hex_88.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FibreRankGat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FR
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings Formalism.MainNotions.G Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂.NZ
variable {R : Ranks} {Tau : Type} [Fintype Tau] (hc : Tau → HCParam R)

theorem Formalism.MainNotions.Gaps.FR.fibreDim_eq : (fibreDim hc : ℝ) = ∏ ρ, Formalism.MainNotions.StandardLattice.dimV (fun i => (((hc ρ).u i : ℚ) : ℝ)) := by sorry
