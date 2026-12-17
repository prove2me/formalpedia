-- Prove2me | Theorems.hex_f1.hex_e6.Thm_GlobalTheory_T_exists_posDef_quadraticForm_hom
-- name    : GlobalTheory.T.exists_posDef_quadraticForm_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:35:48.941333+00:00
-- url     : https://prove2.me/theorems/f1e6c8de-98a1-55aa-a521-dc4504acce62
-- title:
--   T: exists pos Def quadratic Form hom
-- statement:
--   The T construction uses the exists pos Def quadratic Form hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosDefQuadraticFormHomStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosDefQuadraticFormHomStatement.lean#L10-L11

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosDefQuadraticFormHom
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_d7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosDefQuadraticFormHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_posDef_quadraticForm_hom : ∀ (K : Type) [Field K] (A B : AbVar K), ∃ Q : (A ⟶ B) → ℤ, (∀ f g, Q (f + g) + Q (f - g) = 2 * Q f + 2 * Q g) ∧ (∀ f, 0 ≤ Q f) ∧ ∀ f, Q f = 0 → f = 0 := by sorry
