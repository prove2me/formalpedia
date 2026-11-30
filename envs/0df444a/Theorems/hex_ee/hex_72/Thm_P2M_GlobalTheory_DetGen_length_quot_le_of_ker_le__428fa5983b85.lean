-- Prove2me | Theorems.hex_ee.hex_72.Thm_P2M_GlobalTheory_DetGen_length_quot_le_of_ker_le__428fa5983b85
-- name    : P2M_GlobalTheory_DetGen_length_quot_le_of_ker_le__428fa5983b85
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:10:08.929823+00:00
-- url     : https://prove2.me/theorems/ee728501-2722-582c-aa24-5480a2a38be7
-- title:
--   P2 M Global Theory Det Gen length quot le of ker le  428fa5983b85: P2 M Global Theory Det Gen length quot le of ker le  428fa5983b85
-- statement:
--   The P2 M Global Theory Det Gen length quot le of ker le  428fa5983b85 construction uses the P2 M Global Theory Det Gen length quot le of ker le  428fa5983b85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeterminantLemmaDiscreteValuationRingQuotientLen.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeterminantLemmaDiscreteValuationRingQuotientLen.lean#L12-L18

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open IsDiscreteValuationRing
open GlobalTheory GlobalTheory.DetGen
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_GlobalTheory_DetGen_length_quot_le_of_ker_le__428fa5983b85 {R X S : Type} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup S]
    [Module R S] (f : X →ₗ[R] S) (P : Submodule R X) (h : LinearMap.ker f ≤ P) :
    Module.length R (X ⧸ P) ≤ Module.length R S := by sorry

alias «GlobalTheory».«DetGen».«length_quot_le_of_ker_le'» := P2M_GlobalTheory_DetGen_length_quot_le_of_ker_le__428fa5983b85
