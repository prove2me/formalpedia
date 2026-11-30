-- Prove2me | Theorems.hex_f9.hex_b6.Thm_GroundTheory_Arith_Abelian_IsSupersingular_torsionBy_pow_eq_bot
-- name    : GroundTheory.Arith.Abelian.IsSupersingular.torsionBy_pow_eq_bot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:03:42.978134+00:00
-- url     : https://prove2.me/theorems/f9b6d9ad-d0ad-5115-ba00-4acc67d03df5
-- title:
--   Is Supersingular: torsion By pow eq bot
-- statement:
--   The Is Supersingular construction uses the torsion By pow eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L100-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean#L100-L111

import Mathlib
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] (E : WeierstrassCurve F)
  [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
omit [IsAlgClosed F] [E.IsElliptic] hp [CharP F p]

theorem GroundTheory.Arith.Abelian.IsSupersingular.torsionBy_pow_eq_bot (h : IsSupersingular E p) (r : ℕ) :
    AddSubgroup.torsionBy E.toAffine.Point ((p ^ r : ℕ) : ℤ) = ⊥ := by sorry
