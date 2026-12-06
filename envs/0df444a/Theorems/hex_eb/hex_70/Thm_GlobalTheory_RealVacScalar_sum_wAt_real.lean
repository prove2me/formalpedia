-- Prove2me | Theorems.hex_eb.hex_70.Thm_GlobalTheory_RealVacScalar_sum_wAt_real
-- name    : GlobalTheory.RealVacScalar.sum_wAt_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:06:50.939508+00:00
-- url     : https://prove2.me/theorems/eb703dd6-5341-5fe3-85e9-730b05698aa7
-- title:
--   Real Vac Scalar: sum w At real
-- statement:
--   The Real Vac Scalar construction uses the sum w At real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeisenbergRealPointFockVacuumPairingScalar.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeisenbergRealPointFockVacuumPairingScalar.lean#L26-L35

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_9d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergCompressionRealPlaceFockVacuaScalar
import Definitions.hex_1e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuaLocalFactorsStableHeisenbergAway
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsPureTensorBaseVectorAndLocalFactor
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_22.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisenbergRealPointFockVacuumPairingScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
noncomputable section
open GlobalTheory GlobalTheory.RealVacScalar
variable {D : D7}

theorem GlobalTheory.RealVacScalar.sum_wAt_real {S T : HSp D} (w : WO S T) (hw : w.map (finPart D) = 0) :
    ∑ τ : D.what₂.Tau, wAt (.inr τ) w = w := by sorry
