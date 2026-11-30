-- Prove2me | Theorems.hex_f5.hex_ae.Thm_Formalism_MainNotions_BridgeLemma_szf_elem
-- name    : Formalism.MainNotions.BridgeLemma.szf_elem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:29:42.010189+00:00
-- url     : https://prove2.me/theorems/f5ae3623-b852-4aa4-a02e-c9343b847677
-- title:
--   Bridge Lemma: szf elem
-- statement:
--   The Bridge Lemma construction uses the szf elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L182-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBoundOfNorms.lean#L182-L190

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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

theorem Formalism.MainNotions.BridgeLemma.szf_elem (D : D7) (hka : 0 < D.host.ka) (CA N T T' I : ℝ) (hI : 0 < I) (x : LocalDataRealPlace D) (J : Set ℝ) (a e : ℕ)
    (hae : a + e = 2 * D.R.rS + 1) :
    CA * supBe D (D.host.ka * D.host.rdE / gg D) T T' x J * (CA * (D.host.ka * D.host.rdE / gg D) * N / I) ^ a *
        (D.host.rdE ^ e * gg D) =
      CA * (gg D ^ D.R.m * supBe D D.host.ka T T' x J) * (CA * D.host.ka * N / (gg D * I)) ^ a := by sorry
