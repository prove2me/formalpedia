-- Prove2me | Theorems.hex_ea.hex_d5.Thm_LateralTheory_E_H0Kernel_gen_map
-- name    : LateralTheory.E.H0Kernel.gen_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:57:04.883961+00:00
-- url     : https://prove2.me/theorems/ead5bcd5-dd47-4ec6-b086-cb30af06b03e
-- title:
--   H0 Kernel: gen map
-- statement:
--   The H0 Kernel construction uses the gen map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BoundaryKernel/Formal.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BoundaryKernel/Formal.lean#L71-L72

import Mathlib
import Definitions.hex_92.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_BoundaryKernel_Formal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite
open LateralTheory LateralTheory.E LateralTheory.E.H0Kernel
universe w v u
variable {S : Type u} [Category.{0} S] (J : GrothendieckTopology S) (R : Type 1) [Ring R]
variable {R}

theorem LateralTheory.E.H0Kernel.gen_map {U V W : S} (a : V ⟶ U) (b : W ⟶ V) : ((FP R).obj U).map b.op (gen a) = gen (b ≫ a) := by sorry
