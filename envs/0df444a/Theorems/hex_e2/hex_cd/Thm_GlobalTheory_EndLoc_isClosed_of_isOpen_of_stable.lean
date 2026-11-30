-- Prove2me | Theorems.hex_e2.hex_cd.Thm_GlobalTheory_EndLoc_isClosed_of_isOpen_of_stable
-- name    : GlobalTheory.EndLoc.isClosed_of_isOpen_of_stable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:34:04.070511+00:00
-- url     : https://prove2.me/theorems/e2cd3957-2300-46a8-9c56-92cdb4eaeaf6
-- title:
--   End Loc: is Closed of is Open of stable
-- statement:
--   The End Loc construction uses the is Closed of is Open of stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedOfIsOpenOfStable.lean#L15-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedOfIsOpenOfStable.lean#L15-L49

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqNearFibreOfQuotContracts
import Definitions.hex_2d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomDiffUnitSpecialises
import Definitions.hex_57.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqUnitOfPullbackEq
import Definitions.hex_6b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsOpenOfStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndLoc

theorem GlobalTheory.EndLoc.isClosed_of_isOpen_of_stable {S : Scheme.{0}} [IsLocallyNoetherian S] {L : Set S} (ho : IsOpen L)
    (hs : ∀ t ∈ L, ∀ s, s ∈ closure ({t} : Set S) → s ∈ L) : IsClosed L := by sorry
