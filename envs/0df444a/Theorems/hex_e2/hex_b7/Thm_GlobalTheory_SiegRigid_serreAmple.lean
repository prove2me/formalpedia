-- Prove2me | Theorems.hex_e2.hex_b7.Thm_GlobalTheory_SiegRigid_serreAmple
-- name    : GlobalTheory.SiegRigid.serreAmple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:22:26.493406+00:00
-- url     : https://prove2.me/theorems/e2b799a3-ca2e-5bc3-b252-71deb5ad158d
-- title:
--   Sieg Rigid: serre Ample
-- statement:
--   The Sieg Rigid construction uses the serre Ample property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalSiegelObjectOddLevelRigid.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrincipalSiegelObjectOddLevelRigid.lean#L22-L24

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_d6.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidConstant
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidCube
import Definitions.hex_86.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidFiniteOrder
import Definitions.hex_80.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidSeparated
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidSerreAmple
import Definitions.hex_30.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidLevelRigid
import Definitions.hex_aa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSiegelObjectOddLevelRigid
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
open GlobalTheory GlobalTheory.SiegRigid
open GlobalTheory.CechPic GlobalTheory.AmpleRigid

theorem GlobalTheory.SiegRigid.serreAmple : SerreAmpleSt := by sorry
