-- Prove2me | Theorems.hex_e2.hex_a3.Thm_Formalism_FourierDecayAlt_P_PBQ_psi_rn_mulC
-- name    : Formalism.FourierDecayAlt.P.PBQ.psi_rn_mulC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:49:02.266278+00:00
-- url     : https://prove2.me/theorems/e2a37f18-78f1-5f27-9c16-96327158f304
-- title:
--   PBQ: psi rn mul C
-- statement:
--   The PBQ construction uses the psi rn mul C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NegMulCCancel.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NegMulCCancel.lean#L71-L75

import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsS
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsRC
attribute [local instance] Formalism.FourierDecayAlt.P.PBQ.bsRC2

theorem Formalism.FourierDecayAlt.P.PBQ.psi_rn_mulC (z : Fin (2 * ρ + k + 1) → ℂ) (hz : inWb k ρ z) (x y : U.RC k p ρ) :
    psi k (p + ρ) (liftVec k p ρ z) cStd (U.Rn k p ρ (StabilizerDisintegration.HC.mulC x y)) =
      psi k (p + ρ) (liftVec k p ρ z) cStd (U.Rn k p ρ x) * psi k (p + ρ) (liftVec k p ρ z) cStd (U.Rn k p ρ y) := by sorry
