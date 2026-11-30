-- Prove2me | Theorems.hex_fd.hex_ed.Thm_MainStatements_WeightKernel_PLagr_aeval_conj
-- name    : MainStatements.WeightKernel.PLagr.aeval_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:18:02.213335+00:00
-- url     : https://prove2.me/theorems/fded3913-8b5d-54c3-bcc1-c6125ed4e2f2
-- title:
--   PLagr: aeval conj
-- statement:
--   The PLagr construction uses the aeval conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/AevalConj.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/AevalConj.lean#L38-L44

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_9b.hex_55.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideTer
import Definitions.hex_80.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_AevalConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix Polynomial
open scoped ContDiff ComplexConjugate
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PLagr
variable {n : ℕ}

theorem MainStatements.WeightKernel.PLagr.aeval_conj (g g' D : Matrix (Fin n) (Fin n) ℂ) (h1 : g' * g = 1) (h2 : g * g' = 1) (P : ℂ[X]) :
    aeval (g' * D * g) P = g' * aeval D P * g := by sorry
