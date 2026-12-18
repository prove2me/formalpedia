-- Prove2me | Theorems.hex_dd.hex_fc.Thm_GlobalTheory_TwV_pos_at_site
-- name    : GlobalTheory.TwV.pos_at_site
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T21:46:45.063791+00:00
-- url     : https://prove2.me/theorems/ddfc5232-97ec-5558-b0f8-eef375ff61f2
-- title:
--   Tw V: pos at site
-- statement:
--   The Tw V construction uses the pos at site property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SitePlaceInducesPositionEmbeddings.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SitePlaceInducesPositionEmbeddings.lean#L11-L13

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_7a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LamPosOfPosEmb
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_86.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SitePlaceInducesPositionEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.TwV

theorem GlobalTheory.TwV.pos_at_site : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => S.Pos) := by sorry
