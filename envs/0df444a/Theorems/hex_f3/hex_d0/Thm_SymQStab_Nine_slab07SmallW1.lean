-- Prove2me | Theorems.hex_f3.hex_d0.Thm_SymQStab_Nine_slab07SmallW1
-- name    : SymQStab.Nine.slab07SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:09:10.774814+00:00
-- url     : https://prove2.me/theorems/f3d04cfb-8704-513a-97e1-0289328a2a9a
-- title:
--   Slab 07 (53 / 100, 271 / 500) strict inequality, small $W_1$
-- statement:
--   ## Interior slab $07$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[53 / 100,271 / 500]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
--
--   Child of `SymQStab.Nine.slab07` in the Section 4.11 partition.
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab07SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 53 / 100 ≤ ρ → ρ ≤ 271 / 500 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
