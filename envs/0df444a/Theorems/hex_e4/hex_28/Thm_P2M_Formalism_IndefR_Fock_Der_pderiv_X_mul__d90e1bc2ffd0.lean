-- Prove2me | Theorems.hex_e4.hex_28.Thm_P2M_Formalism_IndefR_Fock_Der_pderiv_X_mul__d90e1bc2ffd0
-- name    : P2M_Formalism_IndefR_Fock_Der_pderiv_X_mul__d90e1bc2ffd0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:25:06.135642+00:00
-- url     : https://prove2.me/theorems/e4288112-3fab-5567-8417-21285978ef15
-- title:
--   P2 M Formalism Indef R Fock Der pderiv X mul  d90e1bc2ffd0: P2 M Formalism Indef R Fock Der pderiv X mul  d90e1bc2ffd0
-- statement:
--   The P2 M Formalism Indef R Fock Der pderiv X mul  d90e1bc2ffd0 construction uses the P2 M Formalism Indef R Fock Der pderiv X mul  d90e1bc2ffd0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L837-L841
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L837-L841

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
variable {σ K : Type} [DecidableEq σ] [Fintype K] [DecidableEq K]

theorem P2M_Formalism_IndefR_Fock_Der_pderiv_X_mul__d90e1bc2ffd0 (a b : σ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.pderiv a (MvPolynomial.X b * P) =
      MvPolynomial.X b * MvPolynomial.pderiv a P + (if b = a then P else 0) := by sorry

alias «Formalism».«IndefR».«Fock».«Der».«pderiv_X_mul'» := P2M_Formalism_IndefR_Fock_Der_pderiv_X_mul__d90e1bc2ffd0
