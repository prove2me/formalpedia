-- Prove2me | Theorems.hex_e8.hex_62.Thm_GlobalTheory_WigSep_piScalarRight_eval
-- name    : GlobalTheory.WigSep.piScalarRight_eval
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:19:49.203148+00:00
-- url     : https://prove2.me/theorems/e8628357-d41c-5edb-868e-bb9f1361b4fa
-- title:
--   Wig Sep: pi Scalar Right eval
-- statement:
--   The Wig Sep construction uses the pi Scalar Right eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorCompactActionDerivative.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorCompactActionDerivative.lean#L23-L30

import Definitions.hex_68.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Tpr
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_a0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCompactActionDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.WigSep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.WigSep.piScalarRight_eval (π : CuspSub E a) (Ξ : AlgRep E a) (m : π.V ⊗[ℂ] (Fin Ξ.d → ℂ)) (g : GA E a) (i : Fin Ξ.d) :
    ((TensorProduct.piScalarRight ℂ ℂ π.V (Fin Ξ.d) m) i).1.1 g = ell π Ξ g i m := by sorry
