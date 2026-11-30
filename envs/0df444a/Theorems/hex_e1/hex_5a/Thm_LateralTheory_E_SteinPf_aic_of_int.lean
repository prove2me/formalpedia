-- Prove2me | Theorems.hex_e1.hex_5a.Thm_LateralTheory_E_SteinPf_aic_of_int
-- name    : LateralTheory.E.SteinPf.aic_of_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:49:20.753034+00:00
-- url     : https://prove2.me/theorems/e15a287c-164c-456f-b2e8-4014b8ac9089
-- title:
--   Stein Pf: aic of int
-- statement:
--   The Stein Pf construction uses the aic of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SteinPf.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SteinPf.lean#L17-L23

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_d9.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_SteinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SteinPf
open LateralTheory.E.t_E2Cut

theorem LateralTheory.E.SteinPf.aic_of_int {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (hB : AIC B) (hi : Function.Injective φ)
    (hc : ∀ b : B, φ.IsIntegralElem b → ∃ a, φ a = b) (hn : Nontrivial B) : AIC A := by sorry
