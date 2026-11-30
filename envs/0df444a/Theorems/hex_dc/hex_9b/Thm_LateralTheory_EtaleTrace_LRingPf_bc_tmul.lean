-- Prove2me | Theorems.hex_dc.hex_9b.Thm_LateralTheory_EtaleTrace_LRingPf_bc_tmul
-- name    : LateralTheory.EtaleTrace.LRingPf.bc_tmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:04.0699+00:00
-- url     : https://prove2.me/theorems/dc9b5518-dbc9-5f42-b8f6-198af6de939d
-- title:
--   LRing Pf: bc tmul
-- statement:
--   The LRing Pf construction uses the bc tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L54-L56

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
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
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
variable {R A M N P : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

theorem LateralTheory.EtaleTrace.LRingPf.bc_tmul (B : M →ₗ[R] N →ₗ[R] P) (a a' : A) (x : M) (y : N) :
    bc B (a ⊗ₜ x) (a' ⊗ₜ y) = (a * a') ⊗ₜ B x y := by sorry
