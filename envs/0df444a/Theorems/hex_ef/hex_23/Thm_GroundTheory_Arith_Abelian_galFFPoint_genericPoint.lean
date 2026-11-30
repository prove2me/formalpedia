-- Prove2me | Theorems.hex_ef.hex_23.Thm_GroundTheory_Arith_Abelian_galFFPoint_genericPoint
-- name    : GroundTheory.Arith.Abelian.galFFPoint_genericPoint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:39:53.004289+00:00
-- url     : https://prove2.me/theorems/ef2379cc-4b43-5e16-a3c8-3b74e488ff9b
-- title:
--   Abelian: gal FFPoint generic Point
-- statement:
--   The Abelian construction uses the gal FFPoint generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L195-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilGaloisFunctionField.lean#L195-L199

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_e2.hex_41.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TorsionGalois
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WithZero
open scoped Polynomial.Bivariate
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] (W₀ : WeierstrassCurve K)
variable [DecidableEq L] [W₀.IsElliptic]
omit [DecidableEq L]

theorem GroundTheory.Arith.Abelian.galFFPoint_genericPoint (σ : L ≃ₐ[K] L) :
    galFFPoint W₀ σ (genericPoint (W₀.baseChange L)) = genericPoint (W₀.baseChange L) := by sorry
