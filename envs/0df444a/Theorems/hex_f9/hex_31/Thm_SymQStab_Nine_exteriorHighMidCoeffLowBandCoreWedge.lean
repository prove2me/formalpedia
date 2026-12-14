-- Prove2me | Theorems.hex_f9.hex_31.Thm_SymQStab_Nine_exteriorHighMidCoeffLowBandCoreWedge
-- name    : SymQStab.Nine.exteriorHighMidCoeffLowBandCoreWedge
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T14:26:11.361144+00:00
-- url     : https://prove2.me/theorems/f931a6ce-75d6-554f-a35f-e161f506170b
-- title:
--   Exterior low-band core wedge $\rho\le1939/2000$, $W_1\le3/4$, mid coefficient
-- statement:
--   ## Exterior high-$\rho$ low-band core wedge
--
--   Let $g:\{-1,1\}^N\to\{-1,1\}$ be balanced, monotone and not a dictator. Write $\hat g(i)=\mathbb{E}[g(x)x_i]$, $W_1(g)=\sum_i\hat g(i)^2$ and $F_9(t)=36t^2+126t^4+84t^6+9t^8$. Put $\tau(\rho)=\tfrac{33}{100}-\tfrac{11}{10}(\rho-\tfrac{15}{16})$. Assume
--
--   $$\tfrac23<W_1(g)\le\tfrac34,\qquad \hat g(i)<\tau(\rho)\ \forall i,\qquad \tfrac16+2\bigl(\rho-\tfrac{15}{16}\bigr)<\hat g(i_0)\ \text{for some }i_0,\qquad \tfrac{15}{16}<\rho\le\tfrac{1939}{2000}.$$
--
--   Then $\mathbb{E}[F_9(T_\rho g)]<F_9(\rho)$.
--
--   **Role.** This is the remaining child of the sketch of `SymQStab.Nine.exteriorHighMidCoeffLowBandCore`. That sketch closes $\rho>1939/2000$ and the small-coefficient subcase of $\rho\le1939/2000$ by Khintchine level-one caps plus Courtade–Kumar and Parseval. The wedge is the mid-coefficient window left for a section / Claim~5a cover.
-- source:
--   arXiv:2612.11578 (Symmetric q-stability of Boolean functions on [1/2,9]), Proposition 4.29 (Claim 5a), Claim 1(2), Lemma 3.2(1).

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone fc W1)

theorem SymQStab.Nine.exteriorHighMidCoeffLowBandCoreWedge :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      2 / 3 < W1 g → W1 g ≤ 3 / 4 →
      (∀ i : Fin N, fc g {i} < 33 / 100 - 11 / 10 * (ρ - 15 / 16)) →
      (∃ i : Fin N, 1 / 6 + 2 * (ρ - 15 / 16) < fc g {i}) →
      15 / 16 < ρ → ρ ≤ 1939 / 2000 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by sorry
