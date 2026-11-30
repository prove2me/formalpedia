-- Prove2me | Theorems.hex_fe.hex_a8.Thm_GroundTheory_Global_comap_frobeniusIsogeny_genY
-- name    : GroundTheory.Global.comap_frobeniusIsogeny_genY
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:24:13.065524+00:00
-- url     : https://prove2.me/theorems/fea88d8d-277e-55a8-b104-c320eceb47d1
-- title:
--   Global: comap frobenius Isogeny gen Y
-- statement:
--   The Global construction uses the comap frobenius Isogeny gen Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/InseparableFrobenius.lean#L177-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/InseparableFrobenius.lean#L177-L179

import Mathlib
import Definitions.hex_10.hex_83.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialSeparable
import Definitions.hex_a2.hex_a2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobeniusSep
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_7e.hex_a7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SupersingularPowField
import Definitions.hex_2b.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobenius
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
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F] (E : WeierstrassCurve F) [E.IsElliptic] (p : ℕ) [hp : Fact p.Prime]
  [CharP F p]

theorem GroundTheory.Global.comap_frobeniusIsogeny_genY :
    (frobeniusIsogeny E p).comap (genY (frobeniusTwist E p)) = genY E ^ p := by sorry
