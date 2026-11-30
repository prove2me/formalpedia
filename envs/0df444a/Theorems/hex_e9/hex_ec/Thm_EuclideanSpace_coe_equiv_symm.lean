-- Prove2me | Theorems.hex_e9.hex_ec.Thm_EuclideanSpace_coe_equiv_symm
-- name    : EuclideanSpace.coe_equiv_symm
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:18:56.391069+00:00
-- url     : https://prove2.me/theorems/e9ec4c95-cb31-4d11-bc66-fbc8f7f45ec0
-- title:
--   Euclidean Space: coe equiv symm
-- statement:
--   The source theorem `EuclideanSpace.coe_equiv_symm` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/WithLp.lean#L21-L22

import Mathlib.Analysis.InnerProductSpace.PiL2



open WithLp ENNReal

theorem EuclideanSpace.coe_equiv_symm {ι 𝕜 : Type*} [RCLike 𝕜] :
    ⇑(EuclideanSpace.equiv ι 𝕜).symm = toLp 2 := by sorry
