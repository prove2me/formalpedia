-- Prove2me | Theorems.hex_f7.hex_bd.Thm_GlobalTheory_SURestrict_mul_mem_SUset
-- name    : GlobalTheory.SURestrict.mul_mem_SUset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:43:47.156577+00:00
-- url     : https://prove2.me/theorems/f7bd57db-e222-5033-b832-e5c315afb7bc
-- title:
--   SURestrict: mul mem SUset
-- statement:
--   The SURestrict construction uses the mul mem SUset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExtensionPreservesProperties.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExtensionPreservesProperties.lean#L16-L26

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_8d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtensionPreservesProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SURestrict
variable {n : ℕ}

theorem GlobalTheory.SURestrict.mul_mem_SUset {ε : Fin n → Bool} {a b : Matrix (Fin n) (Fin n) ℂ} (ha : a ∈ SUset ε)
    (hb : b ∈ SUset ε) : a * b ∈ SUset ε := by sorry
