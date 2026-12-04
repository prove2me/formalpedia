-- Prove2me | Theorems.hex_ec.hex_9e.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_contDiff_entry
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.contDiff_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:53:48.902132+00:00
-- url     : https://prove2.me/theorems/ec9ed134-dd8a-5120-9bbe-4d668ff0d2c8
-- title:
--   Wirtinger Operators: cont Diff entry
-- statement:
--   The Wirtinger Operators construction uses the cont Diff entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffOnInvConjDet.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContDiffOnInvConjDet.lean#L105-L106

import Definitions.hex_12.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOfSnd
import Definitions.hex_78.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffOnInvConjDet
import Theorems.hex_31.hex_ce.Thm_Formalism_FourierDecayAlt_P_JCx1_contDiff_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.contDiff_entry {j : ℕ} (a b : Fin j) : ContDiff ℝ ∞ fun Z : MJ j => Z a b := by sorry
