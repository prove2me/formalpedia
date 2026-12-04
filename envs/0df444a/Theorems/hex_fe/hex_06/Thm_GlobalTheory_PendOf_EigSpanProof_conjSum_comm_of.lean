-- Prove2me | Theorems.hex_fe.hex_06.Thm_GlobalTheory_PendOf_EigSpanProof_conjSum_comm_of
-- name    : GlobalTheory.PendOf.EigSpanProof.conjSum_comm_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:27:40.784584+00:00
-- url     : https://prove2.me/theorems/fe065bee-80fd-581b-ae60-d63f7622667b
-- title:
--   Eig Span Proof: conj Sum comm of
-- statement:
--   The Eig Span Proof construction uses the conj Sum comm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralActsOnHeckeEigenspaceOfTypeSections.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralActsOnHeckeEigenspaceOfTypeSections.lean#L17-L24

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_4a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionEigenOfLocalisedFormsSection
import Definitions.hex_f8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralActsOnHeckeEigenspaceOfTypeSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.EigSpanProof
variable {R : Type} [CommRing R] {G : Type} [Group G] [Fintype G]

theorem GlobalTheory.PendOf.EigSpanProof.conjSum_comm_of (w : MonoidAlgebra R G) (m : G) :
    conjSum w * MonoidAlgebra.of R G m = MonoidAlgebra.of R G m * conjSum w := by sorry
