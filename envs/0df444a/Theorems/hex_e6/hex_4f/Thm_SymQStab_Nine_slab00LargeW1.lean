-- Prove2me | Theorems.hex_e6.hex_4f.Thm_SymQStab_Nine_slab00LargeW1
-- name    : SymQStab.Nine.slab00LargeW1
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T08:16:49.424239+00:00
-- url     : https://prove2.me/theorems/e64f183b-159f-5caf-9cc5-cf66a68130d2
-- title:
--   Slab 00 (3 / 20,1 / 4) large $W_1$
-- statement:
--   ## Interior slab $00$, $W_1(g)>1/2$
--
--   For balanced monotone Boolean non-dictator $g$ and $\rho\in[3 / 20,1 / 4]$ with $W_1(g)>1/2$,
--
--   $$\mathbb{E}[F_9(T_\rho g)] < F_9(\rho).$$
-- source:
--   https://arxiv.org/abs/2612.11578 §4.11

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone W1)

theorem SymQStab.Nine.slab00LargeW1 :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      1 / 2 < W1 g → 3 / 20 ≤ ρ → ρ ≤ 1 / 4 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  sorry
