-- Prove2me | Theorems.hex_df.hex_f6.Thm_GlobalTheory_ConsExists_charPolyIn_map
-- name    : GlobalTheory.ConsExists.charPolyIn_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:34:10.286801+00:00
-- url     : https://prove2.me/theorems/dff6d7ff-c114-55de-9cfd-4d9092a1513e
-- title:
--   Cons Exists: char Poly In map
-- statement:
--   The Cons Exists construction uses the char Poly In map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterValuesInjectiveLength.lean#L165-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterValuesInjectiveLength.lean#L165-L176

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_0e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialsSpan
import Definitions.hex_76.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducibleStatement
import Definitions.hex_76.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfResidueSpanEqTopStatement
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOrthogonalIdempotentsHeckeSpanRepStatement
import Definitions.hex_77.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetGenericSumMemHeckeAlgebraStatement
import Definitions.hex_51.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDetMemHeckeAlgebraOfHeckeSpanStatement
import Definitions.hex_c0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetPencilMemHeckeAlgebraStatement
import Definitions.hex_9d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentRankConstOfCharpolyInLocalFunctionsStatement
import Definitions.hex_bf.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentBlockCharPolyEqCharpolyImageStatement
import Definitions.hex_c2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeckeSpanCorrectionDistinctEigenvaluesStatement
import Definitions.hex_dd.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankIdempotentBlockCharPolyOfProjectionStatement
import Definitions.hex_b9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankEqOfActsThroughFirstBlockStatement
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRankMapFieldStatement
import Definitions.hex_24.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionBaseChangeStatement
import Definitions.hex_57.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInjectiveRootsOfNcardRootSetStatement
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDvrExtensionForMonicFamilyStatement
import Definitions.hex_b2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentBlockRootFactorsRankOneDomainStatement
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdOtherRootFactorsActionFirstCoordinateStatement
import Definitions.hex_87.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjOnCharValuesAndLengthQuotientStatement
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlockActionStatement
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_72.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanMapRepEqTop
import Definitions.hex_b3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterValuesInjectiveLength
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConsExists
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
variable {Γ X A : Type} [Group Γ] [CommRing A] {n r t : ℕ}
variable {B : Type} [CommRing B] [Algebra A B]

theorem GlobalTheory.ConsExists.charPolyIn_map {T : Subalgebra A (X → A)} {T' : Subalgebra B (X → B)}
    {rep : X → (Γ →* GL (Fin n) A)} (hT : ∀ f ∈ T, (fun x => algebraMap A B (f x)) ∈ T')
    (h : CharPolyIn T rep) : CharPolyIn T' (fun x => mapRep (algebraMap A B) (rep x)) := by sorry
