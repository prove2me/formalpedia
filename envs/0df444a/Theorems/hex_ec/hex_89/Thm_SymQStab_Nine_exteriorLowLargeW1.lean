-- Prove2me | Theorems.hex_ec.hex_89.Thm_SymQStab_Nine_exteriorLowLargeW1
-- name    : SymQStab.Nine.exteriorLowLargeW1
-- status  : Proved
-- author  : @もち
-- created : 2026-12-11T04:53:24.251542+00:00
-- url     : https://prove2.me/theorems/ec89df53-58f8-532c-902c-a51a1b08ee02
-- title:
--   Strict $q = 9$ stability on $(0, 3/20)$ when $W_1(g) > 1/2$
-- statement:
--   This theorem establishes strict symmetric $q=9$ stability on the low-correlation exterior interval $(0, 3/20)$ in the near-dictator regime $W_1(g) > 1/2$.
--
--   Let $N \ge 0$ and let $g : \{\pm 1\}^N \to \{\pm 1\}$ be a balanced, monotone Boolean function that is not a dictator, with $W_1(g) > 1/2$. For every $\rho \in (0, 3/20)$, let $T_\rho$ denote the Bonami--Beckner noise operator and $F_9(t) = 36t^2 + 126t^4 + 84t^6 + 9t^8$. Then
--
--   $$
--   \mathbb{E}_{x \sim \{-1,1\}^N}\bigl[F_9(T_\rho g(x))\bigr] < F_9(\rho).
--   $$
--
--   Together with `SymQStab.Nine.exteriorLowSmallW1`, this reduces `SymQStab.Nine.exteriorLow`.
-- source:
--   Javanmard, Mirrokni, Woodruff, Symmetric q-Stability of Boolean Functions on [1/2, 9], Section 4.7 (exteriorLow, W_1(g) > 1/2 near-dictator regime)

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.exteriorLowLargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 0 < ρ → ρ < 3 / 20 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
