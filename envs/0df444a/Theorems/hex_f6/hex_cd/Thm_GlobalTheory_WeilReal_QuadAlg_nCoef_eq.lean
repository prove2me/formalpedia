-- Prove2me | Theorems.hex_f6.hex_cd.Thm_GlobalTheory_WeilReal_QuadAlg_nCoef_eq
-- name    : GlobalTheory.WeilReal.QuadAlg.nCoef_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:53:27.141889+00:00
-- url     : https://prove2.me/theorems/f6cd269e-be81-5cb3-b02d-106d8597180d
-- title:
--   Quad Alg: n Coef eq
-- statement:
--   The Quad Alg construction uses the n Coef eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L341-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PderivComm.lean#L341-L355

import Mathlib
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_28.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PderivComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeilReal GlobalTheory.WeilReal.QuadAlg
open Matrix MvPolynomial
open scoped ComplexConjugate
open Formalism.BasicNotions Formalism.IndefR.Datum Formalism.IndefR.Fock.Sk GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {m n : ℕ}
variable {sS BS XS : Matrix (Fin n) (Fin n) ℂ} {sT BT XT : Matrix (Fin m) (Fin m) ℂ} {pS pT : ℕ}

theorem GlobalTheory.WeilReal.QuadAlg.nCoef_eq (hS : IsUnit BS.det) (hT : IsUnit BT.det) (hsS : sS * BS = BS * Formalism.REAL.Jm (sgB pS))
    (hsT : sT * BT = BT * Formalism.REAL.Jm (sgB pT)) (k l : Fin m × Fin n) :
    nCoef sS BS XS sT BT XT pS pT k l = nA (pp pS pT) (aK (BS⁻¹ * XS * BS) (BT⁻¹ * XT * BT)) k l := by sorry
