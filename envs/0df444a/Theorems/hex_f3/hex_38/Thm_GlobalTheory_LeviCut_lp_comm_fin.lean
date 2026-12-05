-- Prove2me | Theorems.hex_f3.hex_38.Thm_GlobalTheory_LeviCut_lp_comm_fin
-- name    : GlobalTheory.LeviCut.lp_comm_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:37:52.256558+00:00
-- url     : https://prove2.me/theorems/f338b358-2457-54d3-91d0-cdaa352e5d85
-- title:
--   Levi Cut: lp comm fin
-- statement:
--   The Levi Cut construction uses the lp comm fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeviProjectionDenominatorsOfHypotheses.lean#L152-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeviProjectionDenominatorsOfHypotheses.lean#L152-L176

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeviProjectionDenominatorsOfHypotheses
import Theorems.hex_9f.hex_35.Thm_Formalism_GradedWeylDivisibility_lclosedeq_fd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
attribute [local instance] Formalism.GradedWeylDivisibility.lclosedeq_fd

theorem GlobalTheory.LeviCut.lp_comm_fin (hDer : ResDer) (p q : ℕ) (a b : Fin (p + q)) (hab : (a : ℕ) < p ↔ (b : ℕ) < p)
    (f g : MvPolynomial (Fin (p + q) × Fin (p + q)) ℚ) :
    lpTen p q (resT ℚ p q (Formalism.CohomologicalDescent.LR.der (p + q) (p + q) b a f)) (resT ℚ p q g) =
      lpTen p q (resT ℚ p q f) (resT ℚ p q (Formalism.CohomologicalDescent.LR.der (p + q) (p + q) a b g)) := by sorry
