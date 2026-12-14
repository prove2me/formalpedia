-- Prove2me | Theorems.hex_ea.hex_f3.Thm_SymQStab_Nine_slab35SmallW1
-- name    : SymQStab.Nine.slab35SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:16:51.948571+00:00
-- url     : https://prove2.me/theorems/eaf3ebb5-274f-5f7b-a5a5-c5f0c5bef168
-- title:
--   Slab 35 (17 / 20,9 / 10) small $W_1$
-- statement:
--   ## Interior slab $35$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[17 / 20,9 / 10]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab35SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 17 / 20 ≤ ρ → ρ ≤ 9 / 10 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
