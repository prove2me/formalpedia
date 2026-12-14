-- Prove2me | Theorems.hex_e9.hex_77.Thm_SymQStab_Nine_exteriorHighMidCoeffMidBand
-- name    : SymQStab.Nine.exteriorHighMidCoeffMidBand
-- status  : Open
-- author  : @pageman
-- created : 2026-12-14T10:06:04.216427+00:00
-- url     : https://prove2.me/theorems/e977983a-b968-5746-94e9-fdce2a27aa30
-- title:
--   Exterior high-$\rho$ mid band $\rho\in(15/16,1-2^{-16}]$, $1/10<\max\hat g(i)<9/20$, $2/3<W_1\le 17/20$
-- statement:
--   ## Exterior high-$\rho$ mid band for mid-size top coefficient, $2/3<W_1(g)\le 17/20$
--
--   Let $g:\{-1,1\}^N\to\{-1,1\}$ be balanced, monotone and not a dictator. Write $\hat g(i)=\mathbb{E}[g(x)x_i]$, $W_1(g)=\sum_i\hat g(i)^2$, and $F_9(t)=36t^2+126t^4+84t^6+9t^8$. Assume
--
--   $$\tfrac23<W_1(g)\le\tfrac{17}{20},\qquad \hat g(i)<\tfrac{9}{20}\ \forall i,\qquad \hat g(i_0)>\tfrac1{10}\ \text{for some } i_0,$$
--
--   and
--
--   $$\tfrac{15}{16}<\rho\le 1-2^{-16}=\tfrac{65535}{65536}.$$
--
--   Then $\mathbb{E}[F_9(T_\rho g)]<F_9(\rho)$.
--
--   This is the bounded-$\rho$ part of `SymQStab.Nine.exteriorHighMidCoeffLargeW1`. The parent proves the tail $\rho\in(1-2^{-16},1)$ directly from the (proved) general Courtade–Kumar theorem, $\mathbb{E}[h((1+T_\rho g)/2)]\ge h((1-\rho)/2)$, combined with the Parseval bound $\mathbb{E}[(1-|T_\rho g|)(1+|T_\rho g|-\rho^2)]\ge(1-\rho)(1+\rho-W_1\rho^2)$ and $255-F_9(t)=(1-|t|)Q(|t|)$, and it obtains the extra hypothesis $W_1(g)\le 17/20$ from the level-one cap `SymQStab.Nine.levelOneCapMidCoeff`. The remaining band corresponds to Claim 5a of the source (the section-relaxation cover of $[15/16,99/100]$) together with the part $[99/100,1-2^{-16}]$ of Claim 5b.
-- source:
--   arXiv:2612.11578 (Symmetric q-stability of Boolean functions on [1/2,9]), Proposition 4.29 (Claim 5), Claim 5a (1,717-leaf subcover of [15/16, 99/100]) and Claim 5b (balanced Courtade–Kumar tail), Table 3 / Appendix G.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsDictator noiseOp F9)
open SymQStab.Structure (IsMonotone fc W1)

theorem SymQStab.Nine.exteriorHighMidCoeffMidBand :
    ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g →
      2 / 3 < W1 g → W1 g ≤ 17 / 20 →
      (∀ i : Fin N, fc g {i} < 9 / 20) → (∃ i : Fin N, 1 / 10 < fc g {i}) →
      15 / 16 < ρ → ρ ≤ 65535 / 65536 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by sorry
