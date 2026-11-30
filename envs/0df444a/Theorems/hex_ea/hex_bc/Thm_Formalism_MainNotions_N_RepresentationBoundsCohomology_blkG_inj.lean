-- Prove2me | Theorems.hex_ea.hex_bc.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_blkG_inj
-- name    : Formalism.MainNotions.N.RepresentationBoundsCohomology.blkG_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:32:41.00817+00:00
-- url     : https://prove2.me/theorems/eabc1587-45f3-5bbf-a4a2-ee1d64fb425b
-- title:
--   Representation Bounds Cohomology: blk G inj
-- statement:
--   The Representation Bounds Cohomology construction uses the blk G inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MapEqOfProdEq.lean#L73-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MapEqOfProdEq.lean#L73-L83

import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
import Definitions.hex_a6.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEqOfProdEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.RepresentationBoundsCohomology
open Matrix Polynomial Formalism.RepresentationBoundsCohomology.ringDataObjects
variable {r t : ℕ} {A : Type} [CommRing A]

theorem Formalism.MainNotions.N.RepresentationBoundsCohomology.blkG_inj {a b : Fin (r + t)} (h : blkG r t a = blkG r t b) (ha : blkG r t a ≠ 0) : a = b := by sorry
