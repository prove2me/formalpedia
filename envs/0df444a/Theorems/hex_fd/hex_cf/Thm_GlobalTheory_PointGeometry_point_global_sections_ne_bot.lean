-- Prove2me | Theorems.hex_fd.hex_cf.Thm_GlobalTheory_PointGeometry_point_global_sections_ne_bot
-- name    : GlobalTheory.PointGeometry.point_global_sections_ne_bot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:16:33.542133+00:00
-- url     : https://prove2.me/theorems/fdcf91b3-1bb7-542b-98ba-46bc110852c9
-- title:
--   Point Geometry: point global sections ne bot
-- statement:
--   The Point Geometry construction uses the point global sections ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PointGlobalSectionsNeBot.lean#L140-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PointGlobalSectionsNeBot.lean#L140-L141

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_ab.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PointGlobalSectionsNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped NNReal
open GlobalTheory GlobalTheory.PointGeometry
variable (F : Type) [Field F] [NumberField F]
variable {F}
variable [StarRing F]
variable (F)

theorem GlobalTheory.PointGeometry.point_global_sections_ne_bot (Y : (pointGeo F).Var) : (pointGeo F).H0 Y 0 ≠ ⊥ := by sorry
