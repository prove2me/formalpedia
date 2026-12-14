-- Prove2me | Theorems.hex_f0.hex_a5.Thm_SymQStab_Nine_slab36SmallW1
-- name    : SymQStab.Nine.slab36SmallW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:16:52.352706+00:00
-- url     : https://prove2.me/theorems/f0a551ad-0e64-5a65-8981-b4c3752ef2b9
-- title:
--   Slab 36 (9 / 10,15 / 16) small $W_1$
-- statement:
--   ## Interior slab $36$, $W_1(g)\le 1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[9 / 10,15 / 16]$ with $W_1(g)\le 1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab36SmallW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      W1 g ≤ 1 / 2 → 9 / 10 ≤ ρ → ρ ≤ 15 / 16 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
