-- Prove2me | Theorems.hex_fd.hex_ab.Thm_GlobalTheory_CollCompare_splits_level
-- name    : GlobalTheory.CollCompare.splits_level
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:28:22.290326+00:00
-- url     : https://prove2.me/theorems/fdab5d1b-83b1-598f-a8b4-8ac6e4bb69d9
-- title:
--   Coll Compare: splits level
-- statement:
--   The Coll Compare construction uses the splits level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CollisionTypingsCompare.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CollisionTypingsCompare.lean#L28-L30

import Mathlib
import Definitions.hex_9a.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VanishingGramTermsBoundParams
import Definitions.hex_aa.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_WordData
import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Definitions.hex_cf.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CollisionTypingsCompare
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2
open GlobalTheory GlobalTheory.CollCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Deg GlobalTheory.IndefiniteRowSideFullHecke.WordCollisionBound

theorem GlobalTheory.CollCompare.splits_level (D : D7) (w : D.what₂.Word) : SplitsE D (D.mem w).A.T := by sorry
