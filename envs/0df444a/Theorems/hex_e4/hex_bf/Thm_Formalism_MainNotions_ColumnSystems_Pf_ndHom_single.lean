-- Prove2me | Theorems.hex_e4.hex_bf.Thm_Formalism_MainNotions_ColumnSystems_Pf_ndHom_single
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ndHom_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T21:42:20.182298+00:00
-- url     : https://prove2.me/theorems/e4bf96e5-5c18-5574-b024-c0510b4f72a4
-- title:
--   Pf: nd Hom single
-- statement:
--   The Pf construction uses the nd Hom single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NdHomSingle.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NdHomSingle.lean#L21-L26

import Definitions.hex_79.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_StdPolyEq
import Definitions.hex_f6.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopOddNeEndAny
import Definitions.hex_92.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProdTensor
import Definitions.hex_7d.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NdHomSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}

theorem Formalism.MainNotions.ColumnSystems.Pf.ndHom_single (v : VarH X) (n : ℕ) : ndHom X (Finsupp.single v n) = n * wN X v := by sorry
