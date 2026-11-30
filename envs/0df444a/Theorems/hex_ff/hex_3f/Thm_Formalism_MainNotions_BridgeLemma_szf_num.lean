-- Prove2me | Theorems.hex_ff.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_szf_num
-- name    : Formalism.MainNotions.BridgeLemma.szf_num
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:11:09.919866+00:00
-- url     : https://prove2.me/theorems/ff3fa27a-f684-4e7f-b340-15fbc67deb60
-- title:
--   Bridge Lemma: szf num
-- statement:
--   The Bridge Lemma construction uses the szf num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L310-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L310-L390

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField

theorem Formalism.MainNotions.BridgeLemma.szf_num (k Δ TTs Ct C N X4 LinearSubstitution : ℝ) (hk : 1 ≤ k) (hC : 1 ≤ C) (hCt : 1 ≤ Ct) (hN0 : 0 < N) (hN : N ≤ 10 * k)
    (hX4 : 1 ≤ X4) (hX5 : 1 ≤ LinearSubstitution) (hK : 4000 * Ct ^ 2 * C ^ 2 ≤ k)
    (hΔ : X4 ^ 2 * LinearSubstitution ^ 2 * k ^ 4 ≤ Δ) (hT : X4 * LinearSubstitution ^ 2 * k ≤ TTs) :
    0 < Δ / 2 - 5 / 2 ∧ N ^ 3 ≤ Δ / 2 ∧ C * Real.pi * N / (Δ / 2 - 5 / 2) ≤ 1 ∧
    LinearSubstitution ≤ Real.sqrt (Δ / (X4 ^ 2 * N ^ 3)) / (Ct * C * 1) ∧
    LinearSubstitution ≤ (Δ / 2 - 5 / 2) / (Real.pi * Ct * C ^ 2 * 1 * X4 * N) ∧
    LinearSubstitution ≤ Real.sqrt (TTs / (Real.pi * Ct * C * 1 * X4)) := by sorry
