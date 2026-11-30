-- Prove2me | Theorems.hex_f1.hex_88.Thm_MetricSelfDualCompletion_Completion_Supplement_completionK_realizer
-- name    : MetricSelfDualCompletion.Completion.Supplement.completionK_realizer
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T06:50:24.801071+00:00
-- url     : https://prove2.me/theorems/f1887d97-61b1-5dcb-b1d8-e2b6571c5bdb
-- title:
--   Lemma 9 / §3.1, stack-machine form: computing the self-orthogonal code K
-- statement:
--   This is the algorithmic step behind Lemma 9, for one fixed tree-stack routine.
--
--   There is a function $F$ on bit strings, computed by a stack-machine `Realizer` whose charge and output volume are polynomially bounded:
--   $$\mathrm{vol}(F(x))+\mathrm{time}(x)\le C(\mathrm{vol}(x)+1)^d .$$
--   Assume the standing assumptions of Appendix A.1: $m,s,H>0$ with $sm\le H$; $M\le\mathbb F_2^N$ self-dual; $\tau$ injective linear with self-orthogonal image and $\mathrm{wt}(\tau x)=s\,\mathrm{wt}(x)$; and $M$ protected through $H$. Let $B_M$ be a row basis of $M$ and $B_C$ a row basis of $C\le\mathbb F_2^m$.
--
--   On input $B_M$, then the $N\times m$ matrix of $\tau$, then $B_C$ (each encoded with `encMatrix`), $F$ outputs a row basis of
--   $$K=M\cap\tau(C)^\perp .$$
--
--   With a host code from Proposition 7, this gives the self-orthogonal code $K$ of Lemma 9, whose CSS code $\mathrm{CSS}(K,K)$ has distance $2d(C)$.
-- source:
--   STOC 2027 submission #5, §3.1 construction of K = M ∩ τ(C)^⊥ (printed p. 7) and Lemma 9 (printed p. 8); Appendix A.1 standing assumptions

import Mathlib
import Definitions.hex_1c.hex_7a.Def_OAIThreeMachineSched01
import Definitions.hex_97.hex_81.Def_MetricSelfDualCompletion_Completion_Supplement_Recovery

namespace MetricSelfDualCompletion.Completion.Supplement

open QAlgorithms OAI.ThreeMachine.StackCompiler

theorem completionK_realizer :
    ∃ (F : List Bool → List Bool) (R : Realizer F),
      (∃ C d : ℕ, ∀ xs, volume (F xs) + R.time xs ≤ C * (volume xs + 1) ^ d) ∧
      ∀ (m N s H b k : ℕ) (M : Code N) (τ : V m →ₗ[ZMod 2] V N) (C : Code m)
        (BM : Matrix (Fin b) (Fin N) (ZMod 2)) (BC : Matrix (Fin k) (Fin m) (ZMod 2)),
        HostAssumptions s H M τ → IsRowBasis BM M → IsRowBasis BC C →
        ∃ (a : ℕ) (B : Matrix (Fin a) (Fin N) (ZMod 2)),
          IsRowBasis B (generalK M τ C) ∧
          F (encMatrix BM ++ encMatrix (mapMatrix τ) ++ encMatrix BC) = encMatrix B := by sorry

end MetricSelfDualCompletion.Completion.Supplement
