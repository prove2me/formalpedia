-- Prove2me | Theorems.hex_f8.hex_24.Thm_GlobalTheory_TopNorm_ipVia_self
-- name    : GlobalTheory.TopNorm.ipVia_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:15:26.000691+00:00
-- url     : https://prove2.me/theorems/f824c2bd-1ff2-5526-9229-8bc6fc08860e
-- title:
--   Top Norm: ip Via self
-- statement:
--   The Top Norm construction uses the ip Via self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClassSumsEqPairingsTopChainLifts.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClassSumsEqPairingsTopChainLifts.lean#L18-L25

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_31.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurOrthogonalityDimPairingEqInnerStatement
import Definitions.hex_79.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLevelFormsSpanDefiniteMultiplicitySpaceStatement
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertInnerRowFormsEqLevelClassSumStatement
import Definitions.hex_7a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HilbertInnerLiftFormsEqBaseLevelHermitianStatement
import Definitions.hex_a8.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanLiftFormsBaseLevelEqHilbertImageStatement
import Definitions.hex_94.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumsEqPairingsTopChainLifts
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.TopNorm

theorem GlobalTheory.TopNorm.ipVia_self {H N : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup N] [Module ℂ N]
    (e : H →ₗ[ℂ] N) (he : Function.Injective e) (u v : H) : ipVia e (e u) (e v) = ⟪u, v⟫_ℂ := by sorry
