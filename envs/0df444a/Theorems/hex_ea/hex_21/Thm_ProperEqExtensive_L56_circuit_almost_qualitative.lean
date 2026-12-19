-- Prove2me | Theorems.hex_ea.hex_21.Thm_ProperEqExtensive_L56_circuit_almost_qualitative
-- name    : ProperEqExtensive.L56.circuit_almost_qualitative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:50:10.540949+00:00
-- url     : https://prove2.me/theorems/ea216ff6-4acd-5abd-810c-291e121cf3da
-- title:
--   Lemma 5.6 (qualitative, almost fixed points) for parametrized circuits
-- statement:
--   This is the qualitative form of Lemma 5.6 of the source for **almost** fixed points of parametrized circuits on the cube, with the tolerance $\epsilon'$ chosen after $\epsilon$.
--
--   Let $F$ be an arithmetic circuit with gates $+,-,\times,\max,\min$ and rational constants, with $1+n$ inputs and $n$ outputs. Read it as the family $F_\epsilon(v)=F(\epsilon,v)$, where input $0$ is the parameter. Let $\delta>0$.
--
--   **Claim.** There is $\epsilon_0>0$ such that for every $0<\epsilon\le\epsilon_0$ there is a tolerance $\epsilon'>0$ with the following property. Let $v\in[0,1]^n$ satisfy $\|v-F_\epsilon(v)\|_2\le\epsilon'$. Then there is a point $w$ with
--
--   1. $\|v-w\|_2\le\delta/2$, and
--   2. for every $\eta>0$, some $0<\epsilon''<\eta$ and some fixed point $v'\in[0,1]^n$ of $F_{\epsilon''}$ satisfy $\|w-v'\|_2<\eta$.
--
--   That is, for small $\epsilon$, every sufficiently good almost fixed point of $F_\epsilon$ is close to a limit point of fixed points as $\epsilon''\to0^+$. The tolerance must depend on $\epsilon$. If $\epsilon$ and $\epsilon'$ could be chosen independently, the statement would be false; see `ProperEqExtensive.L56.uniform_eps_fails`.
--
--   **Formalization Note** Input $0$ carries $\epsilon$, and $v_o$ is stored at index $1+o$. The exact-fixed-point case is `ProperEqExtensive.L56.circuit_qualitative`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.6 (PDF p. 17).

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.L56

open ProperEqExtensive

theorem circuit_almost_qualitative (F : Circuit) (n : ℕ) (δ : ℝ) (hF : F.HasShape (1 + n) n) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ ε' : ℝ, 0 < ε' ∧
    ∀ v : ℕ → ℝ, (∀ k, 1 ≤ k → k < 1 + n → v k ∈ Set.Icc (0 : ℝ) 1) →
      ∑ o ∈ Finset.range n, (v (1 + o) - F.outVal (Function.update v 0 ε) o) ^ 2 ≤ ε' ^ 2 →
      ∃ w : ℕ → ℝ, ∑ k ∈ Finset.range n, (v (1 + k) - w (1 + k)) ^ 2 ≤ (δ / 2) ^ 2 ∧
        ∀ η : ℝ, 0 < η → ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < η ∧ ∃ v' : ℕ → ℝ,
          (∀ k, 1 ≤ k → k < 1 + n → v' k ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ o, o < n → F.outVal (Function.update v' 0 ε'') o = v' (1 + o)) ∧
          ∑ k ∈ Finset.range n, (w (1 + k) - v' (1 + k)) ^ 2 < η ^ 2 := by sorry

end ProperEqExtensive.L56
