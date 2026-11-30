-- Prove2me | Theorems.hex_ff.hex_3f.Thm_GroundTheory_PAdicHodge_points_inv_def
-- name    : GroundTheory.PAdicHodge.points_inv_def
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:19.603115+00:00
-- url     : https://prove2.me/theorems/ff3f75e0-c3c9-495f-b1d7-9bb2b99bcf9d
-- title:
--   PAdic Hodge: points inv def
-- statement:
--   The PAdic Hodge construction uses the points inv def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L19-L20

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
variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]

theorem GroundTheory.PAdicHodge.points_inv_def (f : WithConv (H →ₐ[R] A)) :
    f⁻¹ = toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom R H)) := by sorry
