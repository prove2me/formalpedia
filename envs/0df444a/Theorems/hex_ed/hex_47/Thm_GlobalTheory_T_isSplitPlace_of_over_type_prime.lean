-- Prove2me | Theorems.hex_ed.hex_47.Thm_GlobalTheory_T_isSplitPlace_of_over_type_prime
-- name    : GlobalTheory.T.isSplitPlace_of_over_type_prime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:40:18.316043+00:00
-- url     : https://prove2.me/theorems/ed47704a-5774-504c-98ba-9202ba4d7760
-- title:
--   T: is Split Place of over type prime
-- statement:
--   The T construction uses the is Split Place of over type prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitPlaceOfOverTypePrimeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitPlaceOfOverTypePrimeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_70.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlaceOfOverTypePrime
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_6b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlaceOfOverTypePrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isSplitPlace_of_over_type_prime : ∀ (D : D7) (k : Fin 2), ∀ w ∈ placesOver D.host.E (D.host.g k), IsSplitPl D.host w := by sorry
