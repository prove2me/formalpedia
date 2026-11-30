-- Prove2me | Theorems.hex_de.hex_e4.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_Pol_C
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.hom_Pol_C
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:32:56.597238+00:00
-- url     : https://prove2.me/theorems/dee4d5a1-3f38-58f0-be86-2534b58a69d7
-- title:
--   Standard Monomial Space: hom Pol C
-- statement:
--   The Standard Monomial Space construction uses the hom Pol C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L526-L539
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L526-L539

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.hom_Pol_C (R : Type) [CommRing R] {ι : Type} {n : ℕ} (a : R) :
    (C a : MvPolynomial (ι × Fin n) R) ∈ Pol R n (0 : ι → ℕ) := by sorry
