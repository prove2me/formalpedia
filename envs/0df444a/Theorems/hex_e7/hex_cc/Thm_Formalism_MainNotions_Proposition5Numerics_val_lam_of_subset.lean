-- Prove2me | Theorems.hex_e7.hex_cc.Thm_Formalism_MainNotions_Proposition5Numerics_val_lam_of_subset
-- name    : Formalism.MainNotions.Proposition5Numerics.val_lam_of_subset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:47:59.354838+00:00
-- url     : https://prove2.me/theorems/e7cc1825-0c8c-5ff5-bdfc-058ea8b915bf
-- title:
--   Proposition5 Numerics: val lam of subset
-- statement:
--   The Proposition5 Numerics construction uses the val lam of subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValLamOfSubset.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValLamOfSubset.lean#L47-L51

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.val_lam_of_subset [NeZero n] {ι' : Type*} (LL : Letters ι) (S : Set ι) (LL' : Letters ι') (S' : Set ι')
    (G : MvPolynomial (ι × Fin n) R) (F : MvPolynomial (ι' × Fin n) R)
    (h : ∀ j, sDegs LL S j G ⊆ sDegs LL' S' j F) :
    valS LL' S' F ≤ valS LL S G ∧ lam1S LL S G ≤ lam1S LL' S' F := by sorry
