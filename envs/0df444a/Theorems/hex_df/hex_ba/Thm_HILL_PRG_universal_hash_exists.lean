-- Prove2me | Theorems.hex_df.hex_ba.Thm_HILL_PRG_universal_hash_exists
-- name    : HILL.PRG.universal_hash_exists
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:50:04.427819+00:00
-- url     : https://prove2.me/theorems/dfba60d7-4e43-5929-8f8e-80e43d9ac787
-- title:
--   Universal hash families exist for all polynomial lengths
-- statement:
--   Let $\mathrm{in}_n$ and $\mathrm{out}_n$ be polynomially bounded integer parameters, where $1^n \mapsto 1^{\mathrm{in}_n}$ is computable in polynomial time (no computability assumption is placed on $\mathrm{out}_n$). Then there is a P-time keyed family
--
--   $$
--   h:\{0,1\}^{\kappa_n}\times\{0,1\}^{\mathrm{in}_n}\to\{0,1\}^{\mathrm{out}_n}
--   $$
--
--   that is a (pairwise independent) universal hash function in the sense of Definition 4.6: for every $n$, all distinct $x\neq x'\in\{0,1\}^{\mathrm{in}_n}$ and all $a,a'\in\{0,1\}^{\mathrm{out}_n}$,
--
--   $$
--   \Pr_{Y\in_U\{0,1\}^{\kappa_n}}\big[h_Y(x)=a \wedge h_Y(x')=a'\big]=2^{-2\,\mathrm{out}_n}.
--   $$
--
--   This is the existence statement behind every use of universal hashing in the paper (Constructions 4.13, 4.15 and (6.7)); the matrix construction of Definition 4.7 is one witness.
--
--   **Formalization Note** P-time evaluation is the model's `HashFamily.PTime`: the key and input lengths are computed from the security parameter together with the output length, which is supplied as unary advice, so $\mathrm{out}_n$ may be a mildly nonuniform parameter such as $m_n$ in (6.6).
-- source:
--   Håstad, Impagliazzo, Levin, Luby, A Pseudorandom Generator from Any One-Way Function, SIAM J. Comput. 28(4), 1999, pp. 1377–1378, Definition 4.6 and Definition 4.7 (matrix construction); https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf

import Mathlib
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model

namespace HILL.PRG

/-- Universal hash families exist for every polynomial input length computable from
`1ⁿ` and every polynomially bounded output length. -/
theorem universal_hash_exists (inL outL : ℕ → ℕ)
    (hin : IsPoly inL)
    (hinP : PolyTimeComputable (fun w => List.replicate (inL w.length) true))
    (hout : IsPoly outL) :
    ∃ h : HashFamily, h.IsUniversal ∧ ∀ n, h.inLen n = inL n ∧ h.outLen n = outL n := by sorry

end HILL.PRG
