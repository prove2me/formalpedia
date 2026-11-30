-- Prove2me | Theorems.hex_dd.hex_d7.Thm_SoberonConvexBody_ShellBounds_changed_character_mem_shellStrips
-- name    : SoberonConvexBody.ShellBounds.changed_character_mem_shellStrips
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:26.191854+00:00
-- url     : https://prove2.me/theorems/ddd7c562-01ce-5940-9429-1f9acc1c062c
-- title:
--   Shell Bounds: changed character mem shell Strips
-- statement:
--   A changed character on the shell has direction in an explicit thin strip.
--   The proof does not assume any general-position condition on the perturbed planes.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L44-L85
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L44-L85

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.changed_character_mem_shellStrips (tau eps B M : Real) (hB : 0 < B)
    (hM : 0 < M) (hsmall : |eps| * B ≤ 1/2)
    (hbound : forall u : E4, norm u = 1 -> |angularPerturbation tau u| ≤ B)
    (c : HyperplaneCfg) (q : Fin 4 -> E4)
    (hoff : forall i, |c.offset i| ≤ M*|eps|)
    (hnormal : forall i, norm (c.normal i - q i) ≤ M*|eps|)
    (I : Walsh4.Index) (x : E4)
    (hx : x ∈ symmDiff (radialSet tau eps) (Metric.closedBall (0 : E4) 1))
    (hne : Cells.signCharacter c I x ≠ Cells.signCharacter ⟨q, fun _ => 0⟩ I x) :
    x ∈ shellStrips (1-|eps| * B) (1+|eps| * B) q (6*M*|eps|) := by sorry
