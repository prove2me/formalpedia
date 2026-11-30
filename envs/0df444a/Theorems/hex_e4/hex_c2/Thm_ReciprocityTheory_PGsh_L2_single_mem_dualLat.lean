-- Prove2me | Theorems.hex_e4.hex_c2.Thm_ReciprocityTheory_PGsh_L2_single_mem_dualLat
-- name    : ReciprocityTheory.PGsh.L2.single_mem_dualLat
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:27:12.903505+00:00
-- url     : https://prove2.me/theorems/e4c22db2-3d67-481f-82a8-5a2270d26be8
-- title:
--   L2: single mem dual Lat
-- statement:
--   The L2 construction uses the single mem dual Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ValuationFourierLeOne.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ValuationFourierLeOne.lean#L76-L83

import Definitions.hex_32.hex_33.Def_ReciprocityTheory_DualLattices_ValuationDetEqOfSpanEq
import Definitions.hex_a3.hex_21.Def_ReciprocityTheory_DualLattices_ValuationFourierLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.L2
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]

theorem ReciprocityTheory.PGsh.L2.single_mem_dualLat (AA : HopfOrder (C := C) R N) :
    (Pi.single 0 1 : N → C) ∈ dualLat AA.carrier := by sorry
