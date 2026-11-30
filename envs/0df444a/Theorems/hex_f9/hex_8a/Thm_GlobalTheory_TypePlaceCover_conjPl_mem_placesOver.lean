-- Prove2me | Theorems.hex_f9.hex_8a.Thm_GlobalTheory_TypePlaceCover_conjPl_mem_placesOver
-- name    : GlobalTheory.TypePlaceCover.conjPl_mem_placesOver
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:11:34.759032+00:00
-- url     : https://prove2.me/theorems/f98a315c-8c1b-5a59-9be1-d94174eded41
-- title:
--   Type Place Cover: conj Pl mem places Over
-- statement:
--   The Type Place Cover construction uses the conj Pl mem places Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjPlMemPlacesOver.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ConjPlMemPlacesOver.lean#L42-L45

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.TypeLeaf Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TypePlaceCover
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.TypePlaceCover.conjPl_mem_placesOver {p : ℕ} {w : HeightOneSpectrum (𝓞 H.E)} (hw : w ∈ placesOver H.E p) :
    conjPl H w ∈ placesOver H.E p := by sorry
