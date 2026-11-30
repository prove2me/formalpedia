-- Prove2me | Theorems.hex_f4.hex_79.Thm_ReciprocityTheory_GeometryOfNumbersTheory_norm_le_norm_psi
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.norm_le_norm_psi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:13:35.753519+00:00
-- url     : https://prove2.me/theorems/f479de59-bc83-5fc5-9c60-95719722d648
-- title:
--   Geometry Of Numbers Theory: norm le norm psi
-- statement:
--   The Geometry Of Numbers Theory construction uses the norm le norm psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L220-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L220-L233

import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]

theorem ReciprocityTheory.GeometryOfNumbersTheory.norm_le_norm_psi {r : ℕ} (y : Fin r → mixedEmbedding.mixedSpace K) :
    ‖y‖ ≤ ‖psi K r y‖ := by sorry
