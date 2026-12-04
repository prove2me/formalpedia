-- Prove2me | Theorems.hex_df.hex_2e.Thm_GlobalTheory_HilbAff_exists_basis_fin
-- name    : GlobalTheory.HilbAff.exists_basis_fin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:55:24.722529+00:00
-- url     : https://prove2.me/theorems/df2e5ec9-d827-5210-9b3c-b18e4d156e63
-- title:
--   Hilb Aff: exists basis fin
-- statement:
--   The Hilb Aff construction uses the exists basis fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertSchemeFiniteFreeAlgebraAffineExists.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertSchemeFiniteFreeAlgebraAffineExists.lean#L20-L26

import Mathlib
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CompEqOneIffPush
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_3b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InverseBundleGeneratorPointOfChartUnitsSections
import Definitions.hex_96.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeFunctorIsSheafZariskiStatement
import Definitions.hex_ca.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertChartRepresentableStatement
import Definitions.hex_ae.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenAffineHilbertChartBasicLocusStatement
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineHilbertChartBasicNeighbourhoodStatement
import Definitions.hex_c4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertRepresentingUniversalSubschemeStatement
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeRepresentingQcQsFiniteTypeStatement
import Definitions.hex_41.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertSchemeValuativeCriterionExistenceStatement
import Definitions.hex_72.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertValuativeCriterionUniquenessStatement
import Definitions.hex_8a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSchemeFiniteFreeAlgebraAffineExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.exists_basis_fin (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.Free A B]
    [Module.Finite A B] : ∃ N, Nonempty (Module.Basis (Fin N) A B) := by sorry
