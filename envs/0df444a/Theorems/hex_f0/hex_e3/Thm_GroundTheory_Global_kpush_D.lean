-- Prove2me | Theorems.hex_f0.hex_e3.Thm_GroundTheory_Global_kpush_D
-- name    : GroundTheory.Global.kpush_D
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:50:50.827389+00:00
-- url     : https://prove2.me/theorems/f0e3a4b6-b52b-5ff4-9bc1-237107e0acaf
-- title:
--   Global: kpush D
-- statement:
--   The Global construction uses the kpush D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Differential.lean#L307-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Differential.lean#L307-L310

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_07.hex_f5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_KaehlerPlace
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff nonsingular_iff')
universe u v
variable {F : Type u} [Field F] {L L' : Type*} [Field L] [Algebra F L] [Field L'] [Algebra F L']

theorem GroundTheory.Global.kpush_D (σ : L →ₐ[F] L') (a : L) : kpush σ (D F L a) = D F L' (σ a) := by sorry
