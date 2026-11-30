-- Prove2me | Theorems.hex_f3.hex_23.Thm_MainStatements_WeightKernel_PWeight_contDiff_conjMx
-- name    : MainStatements.WeightKernel.PWeight.contDiff_conjMx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:18:03.213591+00:00
-- url     : https://prove2.me/theorems/f32358cd-f151-52b5-a659-7899c73e421e
-- title:
--   PWeight: cont Diff conj Mx
-- statement:
--   The PWeight construction uses the cont Diff conj Mx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeight.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeight.lean#L71-L75

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_12.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOfNearOfCharpolyEq
import Definitions.hex_dd.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PWeight
variable {n : ℕ}

theorem MainStatements.WeightKernel.PWeight.contDiff_conjMx (Q P : Matrix (Fin n) (Fin n) ℂ) : ContDiff ℝ ∞ (conjMx Q P) := by sorry
