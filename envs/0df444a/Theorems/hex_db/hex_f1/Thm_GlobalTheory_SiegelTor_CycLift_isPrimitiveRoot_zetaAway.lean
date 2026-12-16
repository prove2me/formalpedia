-- Prove2me | Theorems.hex_db.hex_f1.Thm_GlobalTheory_SiegelTor_CycLift_isPrimitiveRoot_zetaAway
-- name    : GlobalTheory.SiegelTor.CycLift.isPrimitiveRoot_zetaAway
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:56:52.477297+00:00
-- url     : https://prove2.me/theorems/dbf17a48-7c50-59df-ae42-f7f289cc4527
-- title:
--   Cyc Lift: is Primitive Root zeta Away
-- statement:
--   The Cyc Lift construction uses the is Primitive Root zeta Away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteLocalDomainLiftCyclotomicAway.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteLocalDomainLiftCyclotomicAway.lean#L27-L29

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteLocalDomainLiftCyclotomicAway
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
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegelTor GlobalTheory.SiegelTor.CycLift

theorem GlobalTheory.SiegelTor.CycLift.isPrimitiveRoot_zetaAway {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (zetaAway n) n := by sorry
