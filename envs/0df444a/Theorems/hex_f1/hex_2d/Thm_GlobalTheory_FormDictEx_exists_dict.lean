-- Prove2me | Theorems.hex_f1.hex_2d.Thm_GlobalTheory_FormDictEx_exists_dict
-- name    : GlobalTheory.FormDictEx.exists_dict
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:35:09.67842+00:00
-- url     : https://prove2.me/theorems/f12d6a2a-0999-592c-ae57-0e14b18dd0ca
-- title:
--   Form Dict Ex: exists dict
-- statement:
--   The Form Dict Ex construction uses the exists dict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDictionaryCmFieldAutomorphic.lean#L337-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDictionaryCmFieldAutomorphic.lean#L337-L342

import Mathlib
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_b8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdelicExtensionOfAlgebraicWeightDefiniteUnStatement
import Definitions.hex_25.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinitePartMulDefiniteUnitaryInfinitePointStatement
import Definitions.hex_2b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitaryRationalMatrixOfFirstPresentationPoStatement
import Definitions.hex_8f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenNhdOneInUnitaryPrincipalCongruenceStatement
import Definitions.hex_e2.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDictionaryCmFieldAutomorphic
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.FormDictEx
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem GlobalTheory.FormDictEx.exists_dict : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (F : FinIso L n) (π : NG.AutRep L n),
    ∃ U, Dict F π U := by sorry
