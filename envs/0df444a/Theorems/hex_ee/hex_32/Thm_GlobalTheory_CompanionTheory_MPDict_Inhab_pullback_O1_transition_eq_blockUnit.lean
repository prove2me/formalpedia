-- Prove2me | Theorems.hex_ee.hex_32.Thm_GlobalTheory_CompanionTheory_MPDict_Inhab_pullback_O1_transition_eq_blockUnit
-- name    : GlobalTheory.CompanionTheory.MPDict.Inhab.pullback_O1_transition_eq_blockUnit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:55:51.208902+00:00
-- url     : https://prove2.me/theorems/ee321dfa-5d67-5b81-9901-5f16aebb645b
-- title:
--   Inhab: pullback O1 transition eq block Unit
-- statement:
--   The Inhab construction uses the pullback O1 transition eq block Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianO1PullbackFubiniStudyMetric.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianO1PullbackFubiniStudyMetric.lean#L73-L79

import Mathlib
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_0b.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianO1PullbackFubiniStudyMetric
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a6.hex_1a.Thm_GlobalTheory_ProjSpace_pullback_O1_transition_eq_blockUnit
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict
open GlobalTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MPDict.Inhab
variable {m : ℕ} {n : Fin (m + 1) → ℕ}

theorem GlobalTheory.CompanionTheory.MPDict.Inhab.pullback_O1_transition_eq_blockUnit (k : Fin (m + 1)) (i j : PUnit → Fin (n k + 1))
    (h : ((O1 ℤ (n k)).pull (prB n k)).U i ⊓ ((O1 ℤ (n k)).pull (prB n k)).U j ≤
      prB n k ⁻¹ᵁ (chart ℤ (n k) (i PUnit.unit) ⊓ chart ℤ (n k) (j PUnit.unit))) :
    ((O1 ℤ (n k)).pull (prB n k)).g i j = blockUnit (i PUnit.unit) (j PUnit.unit) h := by sorry
