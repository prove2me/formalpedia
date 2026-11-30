-- Prove2me | Theorems.hex_f1.hex_92.Thm_UpperTheory_V_K_two_mul_cOne
-- name    : UpperTheory.V.K.two_mul_cOne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:54:46.555854+00:00
-- url     : https://prove2.me/theorems/f192c64e-42f5-59a5-a6eb-d42bf88a0b1f
-- title:
--   K: two mul c One
-- statement:
--   The K construction uses the two mul c One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/Bridge.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/Bridge.lean#L20-L26

import Definitions.hex_fa.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TorsBoundPow
import Definitions.hex_0a.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.K

theorem UpperTheory.V.K.two_mul_cOne (m : ℕ) : 2 * cOne m = m * (m + 5) := by sorry
