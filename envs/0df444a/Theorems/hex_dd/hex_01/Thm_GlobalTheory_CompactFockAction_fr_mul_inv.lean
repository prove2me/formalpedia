-- Prove2me | Theorems.hex_dd.hex_01.Thm_GlobalTheory_CompactFockAction_fr_mul_inv
-- name    : GlobalTheory.CompactFockAction.fr_mul_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:48:22.225949+00:00
-- url     : https://prove2.me/theorems/dd013e49-24c4-58c1-bd3f-0436d428bef8
-- title:
--   Compact Fock Action: fr mul inv
-- statement:
--   The Compact Fock Action construction uses the fr mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactSubgroupsActOnFockVectorsAllSignatures.lean#L187-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactSubgroupsActOnFockVectorsAllSignatures.lean#L187-L188

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_86.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumRealPlacesFockVacuumCharacterStatement
import Definitions.hex_97.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumCharacterPositiveDefiniteSource
import Definitions.hex_9c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitut
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.WeilParts GlobalTheory.VacuumCharacter
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompactFockAction
variable {D : D7}
variable {V : HSp D} (A : Fr V) (τ : D.what₂.Tau)

theorem GlobalTheory.CompactFockAction.fr_mul_inv : A.fr τ * (A.fr τ)⁻¹ = 1 := by sorry
