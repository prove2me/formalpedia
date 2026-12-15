-- Prove2me | Theorems.hex_ea.hex_bd.Thm_P2M_GlobalTheory_TowerWeil_unitOn_zpow__975e202028f3
-- name    : P2M_GlobalTheory_TowerWeil_unitOn_zpow__975e202028f3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:38:20.299753+00:00
-- url     : https://prove2.me/theorems/eabd7d00-61f7-5fae-b8c6-18b8e8012d8a
-- title:
--   P2 M Global Theory Tower Weil unit On zpow  975e202028f3: P2 M Global Theory Tower Weil unit On zpow  975e202028f3
-- statement:
--   The P2 M Global Theory Tower Weil unit On zpow  975e202028f3 construction uses the P2 M Global Theory Tower Weil unit On zpow  975e202028f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfPowEqOne.lean#L102-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOneOfPowEqOne.lean#L102-L103

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_62.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilIsDiagRoot
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsWeilIsRoot
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfPowEqOne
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
open GlobalTheory.ZM GlobalTheory.SiegelTor
noncomputable section
open GlobalTheory GlobalTheory.TowerWeil
open GlobalTheory.CechPic GlobalTheory.DiagPairing

theorem P2M_GlobalTheory_TowerWeil_unitOn_zpow__975e202028f3 {R : Type} [CommRing R] (u : Rˣ) (m : ℤ) : unitOn (u ^ m) = unitOn u ^ m := by sorry

alias «GlobalTheory».«TowerWeil».«unitOn_zpow'» := P2M_GlobalTheory_TowerWeil_unitOn_zpow__975e202028f3
