-- Prove2me | Theorems.hex_ff.hex_d4.Thm_Formalism_MainNotions_G_ColumnFamilies_multideg_mapDomain_tailVar
-- name    : Formalism.MainNotions.G.ColumnFamilies.multideg_mapDomain_tailVar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:20:52.632158+00:00
-- url     : https://prove2.me/theorems/ffd4b78c-6eea-4481-a912-73d10a514f49
-- title:
--   Column Families: multideg map Domain tail Var
-- statement:
--   The Column Families construction uses the multideg map Domain tail Var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/RenameMulRenameMemSpanProductBasis.lean#L39-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/RenameMulRenameMemSpanProductBasis.lean#L39-L59

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_bb.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_StandardPathBasisAnyRing
import Definitions.hex_59.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RenameMulRenameMemSpanProductBasis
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
variable {R : Type} [CommRing R] {N r K : ℕ}

theorem Formalism.MainNotions.G.ColumnFamilies.multideg_mapDomain_tailVar (m : Fin N × Fin K →₀ ℕ) (i : Fin N) :
    multideg (m.mapDomain (tanVar (r := r))) i = multideg m i := by sorry
