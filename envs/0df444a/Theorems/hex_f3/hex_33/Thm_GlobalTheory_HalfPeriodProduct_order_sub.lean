-- Prove2me | Theorems.hex_f3.hex_33.Thm_GlobalTheory_HalfPeriodProduct_order_sub
-- name    : GlobalTheory.HalfPeriodProduct.order_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:54:06.561175+00:00
-- url     : https://prove2.me/theorems/f3333029-79bd-4376-bb9a-9884fd27c324
-- title:
--   Half Period Product: order sub
-- statement:
--   The Half Period Product construction uses the order sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeierstrassPSuperlatticeHalfPeriodProd.lean#L39-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeierstrassPSuperlatticeHalfPeriodProd.lean#L39-L68

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_a2.hex_76.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_IsogenyP
import Definitions.hex_b1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.HalfPeriodProduct
open Formalism.L2.Th1.F

theorem GlobalTheory.HalfPeriodProduct.order_sub (L : PeriodPair) {a : ℂ} (ha : a ∉ L.lattice) (z₀ : ℂ) :
    MeromorphicAt (fun z => L.weierstrassP z - L.weierstrassP a) z₀ ∧
    meromorphicOrderAt (fun z => L.weierstrassP z - L.weierstrassP a) z₀
      = ((ind L (z₀ + a) + ind L (z₀ + -a) - 2 * ind L (z₀ + 0) : ℤ) : WithTop ℤ) := by sorry
