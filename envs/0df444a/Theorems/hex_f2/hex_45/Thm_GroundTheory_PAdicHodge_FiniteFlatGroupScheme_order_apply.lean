-- Prove2me | Theorems.hex_f2.hex_45.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_order_apply
-- name    : GroundTheory.PAdicHodge.FiniteFlatGroupScheme.order_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:48:19.016499+00:00
-- url     : https://prove2.me/theorems/f2456c5b-f7f6-5534-b2eb-7b6b78eff97c
-- title:
--   Finite Flat Group Scheme: order apply
-- statement:
--   The Finite Flat Group Scheme construction uses the order apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L66-L67

import Mathlib
import Definitions.hex_ba.hex_7b.Def_GroundTheory_PAdicHodge_FiniteFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
noncomputable section
open Coalgebra Bialgebra HopfAlgebra WithConv CategoryTheory Algebra.TensorProduct
universe u v w w'
open GroundTheory.PAdicHodge.FiniteFlatGroupScheme
attribute [instance] commRing hopfAlgebra isCocomm finite projective
variable {R : Type u} [CommRing R]

theorem GroundTheory.PAdicHodge.FiniteFlatGroupScheme.order_apply (G : FiniteFlatGroupScheme.{u, v} R) (p : PrimeSpectrum R) :
    G.order p = Module.rankAtStalk G.H p := by sorry
