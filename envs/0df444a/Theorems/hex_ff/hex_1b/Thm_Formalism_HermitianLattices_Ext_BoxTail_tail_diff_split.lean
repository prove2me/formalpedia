-- Prove2me | Theorems.hex_ff.hex_1b.Thm_Formalism_HermitianLattices_Ext_BoxTail_tail_diff_split
-- name    : Formalism.HermitianLattices.Ext.BoxTail.tail_diff_split
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:48:49.808487+00:00
-- url     : https://prove2.me/theorems/ff1bda73-9672-4fde-9541-23e4996c00da
-- title:
--   Box Tail: tail diff split
-- statement:
--   The Box Tail construction uses the tail diff split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/TailDiff.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/TailDiff.lean#L9-L19

import Definitions.hex_b0.hex_62.Def_Formalism_LandauZeroFreeBounds_LogDerivRegionChiOf
import Definitions.hex_c6.hex_c4.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_TailDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.BoxTail

theorem Formalism.HermitianLattices.Ext.BoxTail.tail_diff_split (g : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Icc 1 b, g n = ∑ n ∈ Icc 1 a, g n + ∑ n ∈ Ioc a b, g n := by sorry
