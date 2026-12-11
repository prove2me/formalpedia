-- Prove2me | Theorems.hex_ff.hex_4f.Thm_SymQStab_Half_regime1LargeW1
-- name    : SymQStab.Half.regime1LargeW1
-- status  : Proved
-- author  : @もち
-- created : 2026-12-11T07:20:13.299354+00:00
-- url     : https://prove2.me/theorems/ff4faa1c-8453-5ecf-be2c-a446bb555cc9
-- statement:
--   This theorem establishes the large-degree-1-weight case of the half-order Regime I inequality ($|\rho| \le 1/4$).
--
--   For every $N \ge 0$, every balanced bounded function $f : \{-1,1\}^N \to [-1,1]$ with degree-1 Fourier weight $W_1(f) > 1/2$, and every $\rho \in [-1/4, 1/4]$, the half-order deficit is nonnegative:
--
--   $$
--   0 \le \Delta_\rho(f) = \mathbb{E}[D(T_\rho f)] - D(|\rho|).
--   $$
--
--   Together with `SymQStab.Half.regime1SmallW1`, this reduces `SymQStab.Half.regime1`.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBounded deficit)
open SymQStab.Structure (W1)

theorem SymQStab.Half.regime1LargeW1 :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 1 / 2 < W1 f → |ρ| ≤ 1 / 4 →
      0 ≤ deficit ρ f := by
  sorry
