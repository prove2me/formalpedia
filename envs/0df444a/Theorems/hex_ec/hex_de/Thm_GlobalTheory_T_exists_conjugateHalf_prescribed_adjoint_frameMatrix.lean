-- Prove2me | Theorems.hex_ec.hex_de.Thm_GlobalTheory_T_exists_conjugateHalf_prescribed_adjoint_frameMatrix
-- name    : GlobalTheory.T.exists_conjugateHalf_prescribed_adjoint_frameMatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:50:00.839263+00:00
-- url     : https://prove2.me/theorems/ecde6dce-e0ff-549b-ad28-93b391b1e70a
-- title:
--   T: exists conjugate Half prescribed adjoint frame Matrix
-- statement:
--   The T construction uses the exists conjugate Half prescribed adjoint frame Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsConjugateHalfPrescribedAdjointFrameMatrixStatement.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsConjugateHalfPrescribedAdjointFrameMatrixStatement.lean#L22-L23

import Mathlib
import Definitions.hex_8a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateHalfPrescribedAdjointFrameMatrix
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
import Definitions.hex_c5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVecExistsUnique
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentSumSelfDualFramesBound
import Definitions.hex_f4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdjointFrameMatrixIntegralOfConjugateHalf
import Definitions.hex_4c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatrixReductionEqOfHalfIdempotentSubset
import Definitions.hex_e4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDualHalfLatticeDetectingCharacter
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_af.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConjugateHalfPrescribedAdjointFrameMatrixStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_conjugateHalf_prescribed_adjoint_frameMatrix : ∀ (D : D7) (S T : HSp D) (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D)) (e : AE D), e * e = e → ∀ z : Matrix (Fin S.rank) (Fin T.rank) (EAf D), (∀ i j, toEAf D e * z i j = z i j) → ∃ y : WO S T, IsHalf (cA D e) y ∧ (∀ i j, infPart D (y i j) = 0) ∧ frMapAdj S T βS βT y = z := by sorry
