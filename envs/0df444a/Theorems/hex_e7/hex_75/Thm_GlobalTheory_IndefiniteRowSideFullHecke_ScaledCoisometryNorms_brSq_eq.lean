-- Prove2me | Theorems.hex_e7.hex_75.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ScaledCoisometryNorms_brSq_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms.brSq_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:09:42.707403+00:00
-- url     : https://prove2.me/theorems/e7756147-48dc-5b16-ac8d-0ed1ec7f333c
-- title:
--   Scaled Coisometry Norms: br Sq eq
-- statement:
--   The Scaled Coisometry Norms construction uses the br Sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ScaledCoisometryNorms.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/ScaledCoisometryNorms.lean#L63-L71

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_80.hex_c4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledCoisometryNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br

theorem GlobalTheory.IndefiniteRowSideFullHecke.ScaledCoisometryNorms.brSq_eq {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1) (lam : ι → DomWeight N) (sg : ι → DomWeight n) {T : ℝ}
    (hT : 0 < T) : brSq hN lam sg T = T ^ (-∑ τ, nBr (lam τ) (sg τ)) * orthSq hN lam sg := by sorry
