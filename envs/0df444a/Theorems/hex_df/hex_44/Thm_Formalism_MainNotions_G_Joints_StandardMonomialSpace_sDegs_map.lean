-- Prove2me | Theorems.hex_df.hex_44.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_sDegs_map
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.sDegs_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:11:44.101243+00:00
-- url     : https://prove2.me/theorems/df445367-79d6-48c8-9dd2-9013a3d76602
-- title:
--   Standard Monomial Space: s Degs map
-- statement:
--   The Standard Monomial Space construction uses the s Degs map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L133-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L133-L139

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
variable {R R' : Type} [CommRing R] [CommRing R']

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.sDegs_map [IsDomain R'] (f : R →+* R') (hf : Function.Injective f) {ι : Type} {n : ℕ} (LL : Letters ι)
    (S : Set ι) (j : Fin n) (A : MvPolynomial (ι × Fin n) R) :
    sDegs LL S j (MvPolynomial.map f A) = sDegs LL S j A := by sorry
