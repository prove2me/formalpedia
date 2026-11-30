-- Prove2me | Theorems.hex_dd.hex_85.Thm_MetricSelfDualCompletion_Completion_Host_host_realizer
-- name    : MetricSelfDualCompletion.Completion.Host.host_realizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:23:12.538544+00:00
-- url     : https://prove2.me/theorems/dd8591c8-4126-57dd-8803-bd67fae74f6c
-- title:
--   Proposition 7 (stack-machine form): explicit linear-size self-dual codes
-- statement:
--   This is Proposition 7 of the source, stated for one fixed tree-stack routine rather than for a Turing machine.
--
--   There are constants $c_1,c_2>0$ and a function $F$ on bit strings, computed by a stack-machine `Realizer` $R$ with polynomially bounded charge and output volume:
--   $$\mathrm{vol}(F(x))+\mathrm{time}_R(x)\le C\,(\mathrm{vol}(x)+1)^d .$$
--   The routine has the following property. For every $\Delta\ge1$ there is a self-dual binary code $P\le\mathbb F_2^N$ with
--   $$4\mid N,\qquad c_1\Delta\le N\le c_2\Delta,\qquad d(P)\ge\Delta,$$
--   and on input $1^\Delta$ (encoded as `encNat Δ`) the routine outputs a row basis of $P$ (encoded with `encMatrix`).
--
--   The stack-machine form composes with other routines by pairing and composition. It therefore serves as the host-code subroutine of the main completion machine. The Turing-machine form, Proposition 7, follows from it by the platform bridge `RuntimeBridge.realizer_polytime_of_volume_bound`.
--
--   **Formalization Note** `Realizer`, `volume` and `time` are those of `OAI.ThreeMachine.StackCompiler`, exactly as in the hypothesis of `RuntimeBridge.realizer_polytime_of_volume_bound`.
-- source:
--   STOC 2027 submission #5, Metric Self-Dual Completion and Optimal Additive Hardness, Proposition 7 (printed p. 6) together with Theorem 11 and Proposition 14 (§5, printed pp. 10-14)

import Mathlib
import Definitions.hex_b1.hex_47.Def_QAlgorithms_Defs_TensorCode
import Definitions.hex_1c.hex_7a.Def_OAIThreeMachineSched01
import Definitions.hex_93.hex_5e.Def_MetricSelfDualCompletion_Completion_Codes
import Definitions.hex_d3.hex_b8.Def_MetricSelfDualCompletion_Completion_Encoding

namespace MetricSelfDualCompletion.Completion.Host

open QAlgorithms OAI.ThreeMachine.StackCompiler

theorem host_realizer :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∃ (F : List Bool → List Bool) (R : Realizer F),
      (∃ C d : ℕ, ∀ xs, volume (F xs) + R.time xs ≤ C * (volume xs + 1) ^ d) ∧
      ∀ Δ : ℕ, 1 ≤ Δ →
        ∃ (N : ℕ) (P : Submodule (ZMod 2) (Fin N → ZMod 2)),
          4 ∣ N ∧ c₁ * Δ ≤ N ∧ (N : ℝ) ≤ c₂ * Δ ∧
          IsSelfDual P ∧ (Δ : ℕ∞) ≤ minDistCode P ∧
          ∃ (r : ℕ) (B : Fin r → Fin N → ZMod 2),
            IsRowBasis B P ∧ F (encNat Δ) = encMatrix B := by sorry

end MetricSelfDualCompletion.Completion.Host
