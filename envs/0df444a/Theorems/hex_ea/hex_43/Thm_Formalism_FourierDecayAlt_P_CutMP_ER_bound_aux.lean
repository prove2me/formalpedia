-- Prove2me | Theorems.hex_ea.hex_43.Thm_Formalism_FourierDecayAlt_P_CutMP_ER_bound_aux
-- name    : Formalism.FourierDecayAlt.P.CutMP.ER.bound_aux
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:03:35.689268+00:00
-- url     : https://prove2.me/theorems/ea43ae5b-d417-53d5-b613-96267d16d4b7
-- title:
--   ER: bound aux
-- statement:
--   The ER construction uses the bound aux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutER.lean#L200-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutER.lean#L200-L251

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_b3.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftCapelliOperators
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_82.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyContinuousOn
import Definitions.hex_cb.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutER
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.ER
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
open scoped ComplexConjugate
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.ER.bound_aux (r k N Ntop : ℕ) (A₀ : ℝ) (hN : N ≤ Ntop)
    (hA0 : 100 * ((r : ℝ) + 1) ^ 4 * ((Ntop : ℝ) * (2 * (r : ℝ) + k + 1) ^ 2 + (2 * (r : ℝ) + k + 1) ^ 3) ≤ A₀) :
    B.AB k r + 2 * ((r : ℝ) + 1) * ((N * (2 * r + k + 1) + (2 * r + k + 1 + 5) : ℕ) : ℝ) ≤ A₀ := by sorry
