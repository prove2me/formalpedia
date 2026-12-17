-- Prove2me | Theorems.hex_f0.hex_80.Thm_P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_mulO_la__2615501365c4
-- name    : P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_mulO_la__2615501365c4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:40:23.676196+00:00
-- url     : https://prove2.me/theorems/f0807ef2-28bb-5413-b3ae-2e3747b8b44e
-- title:
--   P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq Mu mul O la  2615501365c4: P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq Mu mul O la  2615501365c4
-- statement:
--   The P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq Mu mul O la  2615501365c4 construction uses the P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq Mu mul O la  2615501365c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/MuConc.lean#L376-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/MuConc.lean#L376-L380

import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Definitions.hex_15.hex_a7.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_RightMoveTrianglesOfUnit
import Definitions.hex_3a.hex_40.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JArith
import Definitions.hex_ee.hex_dd.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SecondConstantHolds
import Definitions.hex_7c.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_16.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MuConc
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Mu
open Formalism.L2.PairingIndexBounds.Eq.Mu Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Car}
variable {N N' : ℕ}

theorem P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_mulO_la__2615501365c4 (T : TaylorLogMetric.Tor D) (hT : ∀ τ x, T.emb τ x = TaylorLogMetric.embT D τ x)
    {M : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {M' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (r : 𝓞 D.host.E) {r' : D.host.E} (hr : (r : D.host.E) = r') {z : TaylorLogMetric.VC D N N'} (hz : z ∈ TaylorLogMetric.La D T M M') :
    J.mulO N N' r' z ∈ TaylorLogMetric.La D T M M' := by sorry

alias «Formalism».«L2».«Ker».«Cd».«PairingIndexBounds».«Eq».«Mu».«mulO_la'» := P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_mulO_la__2615501365c4
