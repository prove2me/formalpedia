-- Prove2me | Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
-- name    : SoberonConvexBody.NearIdentity.equivalence_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:09:37.776688+00:00
-- url     : https://prove2.me/theorems/fd3efd74-4d5d-40af-a822-b057e9be9219
-- title:
--   Near Identity: equivalence apply
-- statement:
--   The Near Identity construction uses the equivalence apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L78-L80
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L78-L80

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity

theorem SoberonConvexBody.NearIdentity.equivalence_apply (A : E4 →ₗ[Real] E4) (k : Real) (hk : k < 1)
    (hA : forall x, norm (A x-x) ≤ k*norm x) (x : E4) :
    equivalence A k hk hA x = A x := by sorry

attribute [defeq] SoberonConvexBody.NearIdentity.equivalence_apply
