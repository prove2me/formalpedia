-- Prove2me | Theorems.hex_db.hex_89.Thm_Formalism_MainNotions_BridgeLemma_mem_cutI
-- name    : Formalism.MainNotions.BridgeLemma.mem_cutI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:19:44.122598+00:00
-- url     : https://prove2.me/theorems/db8942da-307d-487e-8c0f-76757c1721aa
-- title:
--   Bridge Lemma: mem cut I
-- statement:
--   The Bridge Lemma construction uses the mem cut I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyExponentOfFormalDegree.lean#L273-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyExponentOfFormalDegree.lean#L273-L281

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b5.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaBoundOnBoundary
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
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

theorem Formalism.MainNotions.BridgeLemma.mem_cutI (D : D7) (τ : D.what₂.Tau) (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ D.R.k - 2) (d : ℝ) (hd1 : 5 / 2 ≤ d)
    (hd2 : d ≤ (D.s.Del : ℝ) / 2) :
    (cfgOf D τ).v l + (d - vOne D τ l) = d ∧ (d - vOne D τ l) ∈ (cfgOf D τ).cutI l := by sorry
