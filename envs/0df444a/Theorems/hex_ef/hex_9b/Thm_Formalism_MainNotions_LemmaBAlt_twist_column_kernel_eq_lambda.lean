-- Prove2me | Theorems.hex_ef.hex_9b.Thm_Formalism_MainNotions_LemmaBAlt_twist_column_kernel_eq_lambda
-- name    : Formalism.MainNotions.LemmaBAlt.twist_column_kernel_eq_lambda
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:51:19.425698+00:00
-- url     : https://prove2.me/theorems/ef9b5f53-c920-5d4c-a9c1-9511593b061c
-- title:
--   Lemma BAlt: twist column kernel eq lambda
-- statement:
--   The Lemma BAlt construction uses the twist column kernel eq lambda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L617-L666
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L617-L666

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (jj : Fin n)

theorem Formalism.MainNotions.LemmaBAlt.twist_column_kernel_eq_lambda {B : Fin N → ℕ} (Pa : PPath n N LL B) (c : ℤ) (j : ℕ) (hj : ∀ l : Fin N, l.val < j → l ∈ S)
    (J : Finset (Fin n)) :
    twistSub (R := ℤ) LL S jj (Kcol ℤ Pa.mu c j J) = columnLambdaOperator N jj c (Kcol (GLLaurent ℤ n) Pa.mu c j) J := by sorry
