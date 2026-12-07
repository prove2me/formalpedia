-- Prove2me | Theorems.hex_f6.hex_d6.Thm_GlobalTheory_FockMapEx_fockEx_of_derEx
-- name    : GlobalTheory.FockMapEx.fockEx_of_derEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:29:26.278828+00:00
-- url     : https://prove2.me/theorems/f6d60710-36f9-5f57-b45b-d2066dc9e182
-- title:
--   Fock Map Ex: fock Ex of der Ex
-- statement:
--   The Fock Map Ex construction uses the fock Ex of der Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockToSchrodingerMapExistsOfArchHeisenbergDeriva.lean#L18-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockToSchrodingerMapExistsOfArchHeisenbergDeriva.lean#L18-L75

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockMapOfCanonicalCommutationRelationsStatement
import Definitions.hex_a3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueArchimedeanMatrixAdeleExtensionOfComStatement
import Definitions.hex_50.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlaceStatement
import Definitions.hex_33.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativeAdditiveCommutatorStatement
import Definitions.hex_44.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTraceSymplecticFormOrthonormalFramesStatement
import Definitions.hex_7f.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockVacuumGaussianFramesStatement
import Definitions.hex_da.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchrodingerMapExistsOfArchHeisenbergDeriva
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.FockMapEx

theorem GlobalTheory.FockMapEx.fockEx_of_derEx : DerEx → FockEx := by sorry
