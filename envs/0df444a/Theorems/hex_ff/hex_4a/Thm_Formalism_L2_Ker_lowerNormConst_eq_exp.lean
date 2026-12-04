-- Prove2me | Theorems.hex_ff.hex_4a.Thm_Formalism_L2_Ker_lowerNormConst_eq_exp
-- name    : Formalism.L2.Ker.lowerNormConst_eq_exp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:18:43.141494+00:00
-- url     : https://prove2.me/theorems/ff4a6c24-a4c4-5f79-b3fa-67d9341e4d6d
-- title:
--   Ker: lower Norm Const eq exp
-- statement:
--   The Ker construction uses the lower Norm Const eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L480-L497
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LowerTieChain.lean#L480-L497

import Mathlib
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_39.hex_e7.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_TensorFockHolds
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br Formalism.GradedWeylDivisibility Formalism.REAL
open Formalism.MainNotions.product_first_zeroth_parts
variable {D : Formalism.BasicNotions.D7} {u : D.what₂.Word}

theorem Formalism.L2.Ker.lowerNormConst_eq_exp (hI : (D.fm u).SgInterlace) :
    lowerNormConst D u = Real.exp (∑ τ, (-(Formalism.MainNotions.PrimeDegreeVariant.degZ (lamTr D u τ) (sgTr D u τ) : ℝ) * Real.log ((D.mem u).A.T : ℝ) +
      (2 * Real.log |((cBr (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ) : ℤ) : ℝ)| +
        Real.log (kapBr ℝ (Nm_succ D.R).symm (lamTr D u τ) (sgTr D u τ))))) := by sorry
