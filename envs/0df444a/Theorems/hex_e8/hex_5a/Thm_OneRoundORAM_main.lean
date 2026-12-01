-- Prove2me | Theorems.hex_e8.hex_5a.Thm_OneRoundORAM_main
-- name    : OneRoundORAM.main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T18:25:59.310184+00:00
-- url     : https://prove2.me/theorems/e85adb99-f7f5-4c73-acc8-804cf9c9e02f
-- title:
--   One-round ORAM: overhead times state is $\Omega(N_1)$
-- statement:
--   There is an absolute constant $C>0$ with the following property. Take a one-round balls-in-bins ORAM scheme with $m$ state bits, $r$ registers and $w_2$-bit non-ball blocks. Let $B_1$ be finite, $\mathrm{RSp}$ finite and nonempty, and let $s = m + r\log_2(|B_1|+1)$ be the state size. Suppose $|B_1| \ge N_1 \ge 10^6$, the scheme has worst-case overhead $p$ with $1 \le p < C\sqrt{N_1}$, every list of operations has correctness advantage $< 0.001$, and every obliviousness adversary has advantage $< 0.4$. Then $$p\cdot s \;\ge\; C N_1.$$ In particular, every such scheme has overhead $\Omega(\sqrt{N_1})$ or state $\Omega(\sqrt{N_1})$.

import Mathlib
import Definitions.hex_80.hex_59.Def_OneRoundORAM

namespace OneRoundORAM

theorem main : ∃ C : ℝ, 0 < C ∧
    ∀ {B₁ R : Type} [Fintype B₁] [Fintype R] [Nonempty R] (N₁ N₂ m r w₂ p : ℕ)
      (O : OneRound B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂),
      O.IsBallsInBins → N₁ ≤ Fintype.card B₁ → 10 ^ 6 ≤ N₁ →
      O.WorstCaseOverhead p → 1 ≤ p → (p : ℝ) < C * Real.sqrt N₁ →
      (∀ ops, O.corAdv ops < 0.001) →
      (∀ A : OblAdversary N₁ N₂ B₁, O.oblAdv A < 0.4) →
      C * N₁ ≤ p * stateSize m r B₁ := by sorry

end OneRoundORAM
