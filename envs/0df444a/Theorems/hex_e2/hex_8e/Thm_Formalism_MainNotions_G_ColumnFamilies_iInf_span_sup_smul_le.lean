-- Prove2me | Theorems.hex_e2.hex_8e.Thm_Formalism_MainNotions_G_ColumnFamilies_iInf_span_sup_smul_le
-- name    : Formalism.MainNotions.G.ColumnFamilies.iInf_span_sup_smul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:03:01.740374+00:00
-- url     : https://prove2.me/theorems/e28e185f-258f-533f-9fd6-3f68be4dd3d8
-- title:
--   Column Families: i Inf span sup smul le
-- statement:
--   The Column Families construction uses the i Inf span sup smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SaturatedLowerSetSpanOfLowerSetTypesSpan.lean#L13-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SaturatedLowerSetSpanOfLowerSetTypesSpan.lean#L13-L59

import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Definitions.hex_51.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SaturatedLowerSetSpanOfLowerSetTypesSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open scoped Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.ColumnFamilies.iInf_span_sup_smul_le {R M X κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] {b : X → M}
    (hb : LinearIndependent R b) (A : κ → Set X) [Nonempty κ] (q : R) :
    (⨅ i, (Submodule.span R (b '' A i) ⊔ q • Submodule.span R (Set.range b))) ≤
      (⨅ i, Submodule.span R (b '' A i)) ⊔ q • Submodule.span R (Set.range b) := by sorry
