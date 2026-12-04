-- Prove2me | Theorems.hex_ff.hex_dc.Thm_Formalism_L2_Col_blkE_of_hom
-- name    : Formalism.L2.Col.blkE_of_hom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:49:21.10432+00:00
-- url     : https://prove2.me/theorems/ffdcebf8-8668-585a-9c83-209e15592544
-- title:
--   Col: blk E of hom
-- statement:
--   The Col construction uses the blk E of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L105-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L105-L116

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.blkE_of_hom {F : MvPolynomial (ι × Fin n × Fin n) ℂ} {d : ι → ℕ} (h : BlockHomogeneous F d) (τ : ι) : blkE τ F = (d τ : ℂ) • F := by sorry
