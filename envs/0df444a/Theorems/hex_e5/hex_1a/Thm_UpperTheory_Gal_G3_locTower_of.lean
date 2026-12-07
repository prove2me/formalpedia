-- Prove2me | Theorems.hex_e5.hex_1a.Thm_UpperTheory_Gal_G3_locTower_of
-- name    : UpperTheory.Gal.G3.locTower_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:14:05.798781+00:00
-- url     : https://prove2.me/theorems/e51a1814-1eab-59d4-8d36-3499f5a28458
-- title:
--   G3: loc Tower of
-- statement:
--   The G3 construction uses the loc Tower of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/JLocTower.lean#L48-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/JLocTower.lean#L48-L98

import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
import Definitions.hex_17.hex_02.Def_Development_AutomorphicArithmetic_SimultaneousEigenspaces_ExistsAlgEquivRestrictHomOfAlgebraMapCompat
import Definitions.hex_63.hex_d1.Def_Development_AutomorphicArithmetic_SimultaneousEigenspaces_ExistsIsPullbackGeomFiberBaseChangeTower
import Definitions.hex_ed.hex_0e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitDesc
import Definitions.hex_38.hex_09.Def_Development_AutomorphicArithmetic_SimultaneousEigenspaces_EtaleCohomologyCorrOpCommPullback
import Definitions.hex_27.hex_e7.Def_Development_AutomorphicArithmetic_SimultaneousEigenspaces_ExistsBasisSimultaneousEigenspaceOfEquivariantBi
import Definitions.hex_43.hex_35.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PIsoPts
import Definitions.hex_65.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PSplitsPts
import Definitions.hex_d0.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PPtsOfSplits
import Definitions.hex_7f.hex_d2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PSplitsBasic
import Definitions.hex_29.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PBcSplits
import Definitions.hex_e8.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsQProjOverOfIsProjOver
import Definitions.hex_80.hex_80.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_JLocTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.GalV UpperTheory.Gal.Int.Geo TensorProduct
open UpperTheory.Gal.Seam

theorem UpperTheory.Gal.G3.locTower_of :
    UpperTheory.Gal.G3.VBcS → UpperTheory.Gal.Seam.HopEx → NiceBc → LocTower := by sorry
