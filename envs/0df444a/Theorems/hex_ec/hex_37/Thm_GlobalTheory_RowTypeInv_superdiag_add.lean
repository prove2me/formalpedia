-- Prove2me | Theorems.hex_ec.hex_37.Thm_GlobalTheory_RowTypeInv_superdiag_add
-- name    : GlobalTheory.RowTypeInv.superdiag_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:24:37.682941+00:00
-- url     : https://prove2.me/theorems/ec3719af-4ce4-5ec0-8fc7-2f37a0a202d4
-- title:
--   Row Type Inv: superdiag add
-- statement:
--   The Row Type Inv construction uses the superdiag add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L16-L31

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
open GlobalTheory.RowTypeInv
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE
variable {R : Type*} [CommRing R]

theorem GlobalTheory.RowTypeInv.superdiag_add (n r : ℕ) (hr : r ≤ n) (m m' : ℕ → ℕ → R)
    (hm : ∀ s < r, ∀ p, s ≤ p → p < n → m p s = if p = s then 1 else 0)
    (hm' : ∀ s < r, ∀ p, s ≤ p → p < n → m' p s = if p = s then 1 else 0)
    (h : ∀ p < n, ∀ p' < n, ∑ l ∈ Finset.range n, m p l * m' l p' = if p = p' then 1 else 0)
    (i : ℕ) (hi : i + 1 < r) : m i (i + 1) + m' i (i + 1) = 0 := by sorry
