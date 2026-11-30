-- Prove2me | Theorems.hex_f6.hex_15.Thm_GlobalTheory_SepReal_FormalDegreeRatio_isHCParam_sub
-- name    : GlobalTheory.SepReal.FormalDegreeRatio.isHCParam_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T17:13:19.547842+00:00
-- url     : https://prove2.me/theorems/f615ab84-fff7-5190-b763-8b208eaa528a
-- title:
--   Formal Degree Ratio: is HCParam sub
-- statement:
--   The Formal Degree Ratio construction uses the is HCParam sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FormalDegreeLoweringWeightRatioLe.lean#L100-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FormalDegreeLoweringWeightRatioLe.lean#L100-L115

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_de.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdCons
import Definitions.hex_c2.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_PsiFor
import Definitions.hex_8a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_StdGapOfGapLap
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_4c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FormalDegreeLoweringWeightRatioLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.FormalDegreeRatio

theorem GlobalTheory.SepReal.FormalDegreeRatio.isHCParam_sub {N : ℕ} {lam : Fin N → ℝ} (s : Fin N) (hl : Formalism.QuantumDeterminants.IsHCParam lam)
    (hw : ∀ a c, a < c → 2 ≤ lam a - lam c) : Formalism.QuantumDeterminants.IsHCParam (lam - Pi.single s 1) := by sorry
