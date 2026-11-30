-- Prove2me | Theorems.hex_f0.hex_07.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockHodgeTateJumps_closed_of_all
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BlockHodgeTateJumps.closed_of_all
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:38:37.392017+00:00
-- url     : https://prove2.me/theorems/f007c12d-05ff-56cb-8ef8-0ea2739c9cce
-- title:
--   Block Hodge Tate Jumps: closed of all
-- statement:
--   The Block Hodge Tate Jumps construction uses the closed of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BlockHodgeTateJumps.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BlockHodgeTateJumps.lean#L102-L104

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_35.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockHodgeTateJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockHodgeTateJumps

theorem GlobalTheory.IndefiniteRowSideFullHecke.BlockHodgeTateJumps.closed_of_all (h : ∀ D : D7, BlockJumps_at D) (𝒞 : FamClass) : BlockJumpsClosed 𝒞 := by sorry
