-- Prove2me | Theorems.hex_e1.hex_f0.Thm_SoberonConvexBody_NearIdentity_map_norm_le
-- name    : SoberonConvexBody.NearIdentity.map_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:13:47.884017+00:00
-- url     : https://prove2.me/theorems/e1f04bfc-794b-43ba-b81e-b6531452c6d1
-- title:
--   Near Identity: map norm le
-- statement:
--   The Near Identity construction uses the map norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L82-L88
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L82-L88

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity

theorem SoberonConvexBody.NearIdentity.map_norm_le (A : E4 →ₗ[Real] E4) (k : Real)
    (hA : forall x, norm (A x-x) ≤ k*norm x) (x : E4) :
    norm (A x) ≤ (1+k)*norm x := by sorry
