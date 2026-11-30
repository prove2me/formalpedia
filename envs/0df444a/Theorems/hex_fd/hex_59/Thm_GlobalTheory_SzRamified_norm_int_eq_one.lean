-- Prove2me | Theorems.hex_fd.hex_59.Thm_GlobalTheory_SzRamified_norm_int_eq_one
-- name    : GlobalTheory.SzRamified.norm_int_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:26:36.617308+00:00
-- url     : https://prove2.me/theorems/fd593fd1-e70e-4e8d-8c85-ed33f8506053
-- title:
--   Sz Ramified: norm int eq one
-- statement:
--   The Sz Ramified construction uses the norm int eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicValuationBoundAtRamifiedPrime.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicValuationBoundAtRamifiedPrime.lean#L13-L15

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_71.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationBoundAtRamifiedPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open NumberField GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F
open GlobalTheory.CMVal GlobalTheory.HeckeGal
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.SzRamified

theorem GlobalTheory.SzRamified.norm_int_eq_one {l : ℕ} [Fact l.Prime] {z : ℤ} (h : ¬ (l : ℤ) ∣ z) : ‖(z : ℂ_[l])‖ = 1 := by sorry
