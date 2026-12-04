-- Prove2me | Theorems.hex_db.hex_99.Thm_GroundTheory_Global_Elliptic_latticeEnd_eq_of_homothetic
-- name    : GroundTheory.Global.Elliptic.latticeEnd_eq_of_homothetic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:30:18.955824+00:00
-- url     : https://prove2.me/theorems/db99b2cb-abd5-580d-ad9f-600bcdd02a41
-- title:
--   Elliptic: lattice End eq of homothetic
-- statement:
--   The Elliptic construction uses the lattice End eq of homothetic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupAction.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupAction.lean#L24-L37

import Mathlib
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic

theorem GroundTheory.Global.Elliptic.latticeEnd_eq_of_homothetic {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : (L'.lattice : Set ℂ) = (c * ·) '' L.lattice) : latticeEnd L' = latticeEnd L := by sorry
