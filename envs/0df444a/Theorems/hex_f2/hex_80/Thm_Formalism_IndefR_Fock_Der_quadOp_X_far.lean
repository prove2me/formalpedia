-- Prove2me | Theorems.hex_f2.hex_80.Thm_Formalism_IndefR_Fock_Der_quadOp_X_far
-- name    : Formalism.IndefR.Fock.Der.quadOp_X_far
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:55.660116+00:00
-- url     : https://prove2.me/theorems/f280936a-70fd-51ec-a776-9647221c9c55
-- title:
--   Der: quad Op X far
-- statement:
--   The Der construction uses the quad Op X far property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L197-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L197-L206

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}
open Classical

theorem Formalism.IndefR.Fock.Der.quadOp_X_far (τ τ' : D.what₂.Tau) (h : τ' ≠ τ) (sS BS XS : Matrix (Fin n) (Fin n) ℂ)
    (sT BT XT : Matrix (Fin m) (Fin m) ℂ) (pS pT : ℕ) (i : Fin m) (c : Fin n) (P : MvPolynomial (FVar D m n) ℂ) :
    quadOp τ sS BS XS sT BT XT pS pT (MvPolynomial.X (τ', i, c) * P) =
      MvPolynomial.X (τ', i, c) * quadOp τ sS BS XS sT BT XT pS pT P := by sorry
