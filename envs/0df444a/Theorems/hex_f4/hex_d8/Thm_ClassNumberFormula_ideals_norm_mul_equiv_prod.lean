-- Prove2me | Theorems.hex_f4.hex_d8.Thm_ClassNumberFormula_ideals_norm_mul_equiv_prod
-- name    : ClassNumberFormula.ideals_norm_mul_equiv_prod
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T11:26:28.009124+00:00
-- url     : https://prove2.me/theorems/f4d8ec22-403a-57fa-9b0f-3a146779e61e
-- title:
--   Ideals of norm $mn$ biject with pairs when $\gcd(m,n)=1$
-- statement:
--   Let $K$ be a number field and let $m,n$ be nonzero natural numbers with $\gcd(m,n)=1$. Then there is a bijection
--
--   $$
--   \{I\subseteq\mathcal{O}_K:N(I)=mn\}\;\simeq\;\{A:N(A)=m\}\times\{B:N(B)=n\}.
--   $$
--
--   The forward map sends an ideal $I$ of norm $mn$ to the unique pair $(A,B)$ of ideals with $A\cdot B=I$, $N(A)=m$ and $N(B)=n$, obtained by grouping the prime-power factors of $I$ according to whether their absolute norms divide $m$ or $n$. The reverse map is $(A,B)\mapsto A\cdot B$; multiplicativity of the absolute norm together with $\gcd(N(A),N(B))=1$ ensures $N(AB)=mn$, and unique factorization of ideals supplies the inverse.
--
--   **Formalization Note.** The statement is packaged as `Nonempty` of an `Equiv` so that it is a proposition suitable for a platform theorem, while still exposing a concrete bijection to cardinality arguments.
-- source:
--   Marcus, Number Fields, Ch. 7 (ideal-norm multiplicativity / CRT for Dedekind domains); Prove2Me ClassNumberFormula tree

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField

namespace ClassNumberFormula

theorem ideals_norm_mul_equiv_prod (K : Type*) [Field K] [NumberField K]
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : Nat.Coprime m n) :
    Nonempty
      ({I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} ≃
        {I : Ideal (𝓞 K) // Ideal.absNorm I = m} ×
          {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) := by sorry

end ClassNumberFormula
