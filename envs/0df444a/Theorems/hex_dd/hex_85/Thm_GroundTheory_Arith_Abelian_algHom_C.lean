-- Prove2me | Theorems.hex_dd.hex_85.Thm_GroundTheory_Arith_Abelian_algHom_C
-- name    : GroundTheory.Arith.Abelian.algHom_C
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:25:35.489132+00:00
-- url     : https://prove2.me/theorems/dd85576a-3eb7-561e-9966-218bd6c89bbe
-- title:
--   Abelian: alg Hom C
-- statement:
--   The Abelian construction uses the alg Hom C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupInverse.lean#L25-L28

import Mathlib
import Definitions.hex_29.hex_5d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupLaw
import Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {T : Type*} [CommRing T] [Algebra R T] (ψ : MvPowerSeries (Fin 2) R →ₐ[R] T)

theorem GroundTheory.Arith.Abelian.algHom_C (r : R) : ψ (MvPowerSeries.C r) = algebraMap R T r := by sorry
