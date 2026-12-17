-- Prove2me | Theorems.hex_f1.hex_bb.Thm_GlobalTheory_T_homogeneousComponent_chernClassesOfRoots
-- name    : GlobalTheory.T.homogeneousComponent_chernClassesOfRoots
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:02:43.121999+00:00
-- url     : https://prove2.me/theorems/f1bb3f0c-6fd9-55d1-9b6d-375a311b39ce
-- title:
--   T: homogeneous Component chern Classes Of Roots
-- statement:
--   The T construction uses the homogeneous Component chern Classes Of Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HomogeneousComponentChernClassesOfRootsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HomogeneousComponentChernClassesOfRootsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_77.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomogeneousComponentChernClassesOfRoots
import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_7c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomogeneousComponentChernClassesOfRootsStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.homogeneousComponent_chernClassesOfRoots : ∀ {ι : Type} (m : ι → ℕ) (Q : MvPolynomial (ι × ℕ) ℝ) (d : ℕ), homogeneousComponent d (chernRoots m Q) = chernRoots m (weightedHomogeneousComponent Prod.snd d Q) := by sorry
