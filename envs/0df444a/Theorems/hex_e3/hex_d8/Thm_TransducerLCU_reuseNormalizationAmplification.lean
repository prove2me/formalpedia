-- Prove2me | Theorems.hex_e3.hex_d8.Thm_TransducerLCU_reuseNormalizationAmplification
-- name    : TransducerLCU.reuseNormalizationAmplification
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-12T20:00:19.058012+00:00
-- url     : https://prove2.me/theorems/e3d8058f-3b69-5b96-ac96-a4e81d8a09a9
-- title:
--   Three-query robust normalization of a near-unitary signal block
-- statement:
--   Let $U$ be unitary and $P$ an orthogonal projector. Put $Q=PUP$, assumed to be a contraction, and $R=I-2P$. Then the signal compression of $-URU^\dagger RU$ is $3Q-4QQ^\dagger Q$. If $V$ is a contraction satisfying $VV^\dagger V=V$, this signal compression is at distance at most $5\|2Q-V\|$ from $V$. This allows one to restore normalization one when the signal block is close to half a unitary on the signal subspace.
-- source:
--   Robust oblivious amplitude amplification used in https://arxiv.org/abs/2609.40073v1, Theorem 3.5.

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Matrix
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.reuseNormalizationAmplification {ι : Type} [Fintype ι] [DecidableEq ι]
    (U P V : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hP : Pᴴ = P) (hPP : P * P = P)
    (hV : V * Vᴴ * V = V) (hnV : ‖V‖ ≤ 1) (hnQ : ‖P * U * P‖ ≤ 1) :
    let Q := P * U * P
    let R := 1 - (2 : ℂ) • P
    (-(P * U * R * Uᴴ * R * U * P) = (3 : ℂ) • Q - (4 : ℂ) • (Q * Qᴴ * Q) ∧
      ‖-(P * U * R * Uᴴ * R * U * P) - V‖ ≤ 5 * ‖(2 : ℂ) • Q - V‖) := by sorry
