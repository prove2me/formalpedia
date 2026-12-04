-- Prove2me | Theorems.hex_f8.hex_e6.Thm_Formalism_IndefR_Fock_Der_mn_F
-- name    : Formalism.IndefR.Fock.Der.mn_F
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:44:42.797754+00:00
-- url     : https://prove2.me/theorems/f8e6d2b2-e17b-5799-a929-edd368da1342
-- title:
--   Der: mn F
-- statement:
--   The Der construction uses the mn F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L800-L816
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L800-L816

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

theorem Formalism.IndefR.Fock.Der.mn_F {pS pT : ℕ} {GS sS BS XS : Matrix (Fin n) (Fin n) ℂ} {GT sT BT XT : Matrix (Fin m) (Fin m) ℂ}
    (hS : IsONBasis GS sS BS pS) (hT : IsONBasis GT sT BT pT) (k l : Fin m × Fin n) :
    mCoef sS BS XS sT BT XT pS pT k l =
      (if (PosF pS pT k.1 k.2 ↔ PosF pS pT l.1 l.2) then fCoord BS BT pS pT (adX XS XT (unitMap BS BT l.1 l.2)) k else 0) ∧
    nCoef sS BS XS sT BT XT pS pT k l =
      (if (PosF pS pT k.1 k.2 ↔ PosF pS pT l.1 l.2) then 0 else fCoord BS BT pS pT (adX XS XT (unitMap BS BT l.1 l.2)) k) := by sorry
