-- Prove2me | Theorems.hex_f0.hex_91.Thm_collatz_27_mod32_escaping_residual_after_three_inverse_runs_after_uniform_certificate_256
-- name    : collatz_27_mod32_escaping_residual_after_three_inverse_runs_after_uniform_certificate_256
-- status  : Open
-- author  : @ichxorya
-- created : 2026-12-07T05:14:46.143012+00:00
-- url     : https://prove2.me/theorems/f0910f6a-1765-507e-83c8-8bc03db5f5ce
-- title:
--   Smaller Collatz mergers on the escaping 27 modulo 32 branch after the three-run search — after the uniform $2^{256}$ certificate
-- statement:
--   This is the theorem `collatz_27_mod32_escaping_residual_after_three_inverse_runs` with one more hypothesis.
--
--   Keep every hypothesis and the conclusion of `collatz_27_mod32_escaping_residual_after_three_inverse_runs` exactly as stated there. In addition, assume that the residue class of $n$ modulo $2^{256}$ carries **no** uniform affine descent certificate:
--
--   $$
--   \mathrm{cert}\bigl(256,\;(n) \bmod 2^{256}\bigr)=\mathrm{false},
--   $$
--
--   where $\mathrm{cert}$ is the definition `syracuseAffineCertificate`. Under these hypotheses the same conclusion is claimed.
--
--   The certificate decides, by a finite computation on the residue alone, whether every member of the residue class modulo $2^{256}$ drops below itself under the Syracuse map. Every number whose class is certified is already handled by the proved theorem `collatz_coalescence_of_affine_certificate`. So this statement is exactly what remains of the parent once all those classes are removed. In practice, the extra hypothesis excludes every $n$ whose Syracuse orbit provably drops below its start within the parity information carried by $n \bmod 2^{256}$, i.e. orbits that drop within roughly $400$ Collatz steps, well beyond the 128-step horizon already assumed in the parent.
--
--   **Formalization Note** The statement is the parent statement with the hypothesis `hcert : syracuseAffineCertificate 256 (n % 2 ^ 256) = false` added before the colon.
-- source:
--   Escaping residual of https://prove2.me/theorems/20acab9f-1642-5317-8d00-78b3b68e3049 . Height bounds: https://prove2.me/theorems/230212cd-698c-5e5f-b3af-0f564613dd4f . The periodic alternative is referred to the existing Syracuse cycle branch https://prove2.me/theorems/e108a9c0-9ea8-4841-96f2-78bb716d0525 . Finite convergence: https://prove2.me/theorems/1ec5c0bd-96d1-5f51-92ab-efc53ccfe223 . Distinct-prefix counting: https://prove2.me/theorems/1aaac8d6-7481-5ab9-b45a-36f082dd7304 . ; residual sieve: R. Terras, Acta Arith. 30 (1976) 241-252 (coefficient stopping time)

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_aa.hex_a1.Def_collatzMinPreimage
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Factorization.Basic
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate

theorem collatz_27_mod32_escaping_residual_after_three_inverse_runs_after_uniform_certificate_256 (n T : ℕ)
    (hlarge : 1358954496 ≤ n) (hclass : n % 32 = 27)
    (hmod9 : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 7)
    (hpreimage : ∀ t : ℕ, t ≤ 128 → n ≤ collatzMinPreimage 16 (collatzStep^[t] n))
    (h81 : n % 81 ≠ 10)
    (h9216 : n % 9216 ≠ 1563)
    (havoid : ∀ a m : ℕ, 3 * 2 ^ (a + m) ≤ 3 ^ m →
      ¬ 3 ^ m ∣ 2 ^ a * (3 * n + 1) + 1)
    (hescape : ∀ H : ℕ, ∃ u : ℕ, ∀ t : ℕ, u ≤ t → H < collatzStep^[t] n)
    (hfloor : ∀ t e q : ℕ, 0 < q → ¬ 2 ∣ q → ¬ 3 ∣ q →
      collatzStep^[t] n = 2^e*q → 1291845632 ≤ q)
    (hT : ∀ t : ℕ, T ≤ t → n^4 < collatzStep^[t] n)
    (hsearch : ¬ (∃ t : ℕ, t < T ∧ ∃ x e h q : ℕ → ℕ,
      x 0 = collatzStep^[t] n ∧ 0 < x 3 ∧ x 3 < n ∧
      (∀ i < 3, 0 < q i ∧ 2^(e i)*x i+1 = 3^(h i)*q i ∧
         x (i+1)+1 = 2^(h i)*q i) ∧
      (∀ i < 3, 2^(e i)*x i+1 < n^((3-i)+1))))
    (hcount : ∀ s L : ℕ, 0 < L →
      let y := syracuseStep^[s+1] n
      let E := ((Finset.range L).filter fun k =>
        3^k ≤ 2^((Finset.range k).sum fun i => (3*syracuseStep^[i] y+1).factorization 2)).card
      (n-1+E)^9*(n-6) ≤ y^9*(n-6+6*((L+1)/2)))
    (hcert : syracuseAffineCertificate 256 (n % 2 ^ 256) = false) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k := by sorry
