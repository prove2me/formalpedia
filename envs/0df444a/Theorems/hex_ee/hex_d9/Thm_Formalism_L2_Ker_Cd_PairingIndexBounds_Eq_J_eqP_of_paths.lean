-- Prove2me | Theorems.hex_ee.hex_d9.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_eqP_of_paths
-- name    : Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.eqP_of_paths
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:08:07.826955+00:00
-- url     : https://prove2.me/theorems/eed98b62-4ca1-5d9b-9f6b-d3271f04c3d7
-- title:
--   J: eq P of paths
-- statement:
--   The J construction uses the eq P of paths property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/SecondConstantHolds.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/SecondConstantHolds.lean#L61-L64

import Definitions.hex_8c.hex_a4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_HenselQuad
import Definitions.hex_8e.hex_5e.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JFinal
import Definitions.hex_d9.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StarSqrtNeg
import Definitions.hex_ee.hex_dd.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SecondConstantHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Car}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {B : Cd.Base D cc δ}

theorem Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.eqP_of_paths (B : Cd.Base D cc δ) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hδ0 : δ ≠ 0)
    (hS : B.StdOK) (χ : TaylorLogMetric.IdE D → ℂ) (hχ : TaylorLogMetric.IsChi D χ)
    (hSq : SqP D B.tor) (hTL : Tr0L D B.tor) (hTR : Tr0R D B.tor) : B.EqP χ := by sorry
