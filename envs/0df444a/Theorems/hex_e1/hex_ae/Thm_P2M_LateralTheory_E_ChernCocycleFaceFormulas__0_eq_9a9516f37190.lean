-- Prove2me | Theorems.hex_e1.hex_ae.Thm_P2M_LateralTheory_E_ChernCocycleFaceFormulas__0_eq_9a9516f37190
-- name    : P2M_LateralTheory_E_ChernCocycleFaceFormulas__0_eq_9a9516f37190
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:54:01.657953+00:00
-- url     : https://prove2.me/theorems/e1ae5cbe-8be2-4072-8376-4a88ae8d2ff0
-- title:
--   P2 M Lateral Theory E Chern Cocycle Face Formulas  0 eq 9a9516f37190: P2 M Lateral Theory E Chern Cocycle Face Formulas  0 eq 9a9516f37190
-- statement:
--   The P2 M Lateral Theory E Chern Cocycle Face Formulas  0 eq 9a9516f37190 construction uses the P2 M Lateral Theory E Chern Cocycle Face Formulas  0 eq 9a9516f37190 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleSecond.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleSecond.lean#L8-L10

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_31.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleFaceFormulas

theorem P2M_LateralTheory_E_ChernCocycleFaceFormulas__0_eq_9a9516f37190 : (SimplexCategory.δ (0 : Fin 3) : SimplexCategory.mk 1 ⟶ SimplexCategory.mk 2) =
    SimplexCategory.subinterval 1 1 (by omega) := by sorry

alias «LateralTheory».«E».«ChernCocycleFaceFormulas».«δ0_eq» := P2M_LateralTheory_E_ChernCocycleFaceFormulas__0_eq_9a9516f37190
