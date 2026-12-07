-- Prove2me | Theorems.hex_ff.hex_7d.Thm_CityOneMore_oprf_2hashdh
-- name    : CityOneMore.oprf_2hashdh
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:20.935511+00:00
-- url     : https://prove2.me/theorems/ff7d7f19-07dc-5f50-be5b-797824e3a6ae
-- title:
--   One-more unpredictability of 2HashDH from the chosen-target gap one-more assumption
-- statement:
--   Let $\varphi$ be an automorphism of a finite commutative group $G$, and $H_1:X\to G$, $H_2:X\times G\to Y$ uniform random oracles; $F(x)=H_2(x,\varphi(H_1(x)))$. A malicious client $A$ has at most $q_1$ queries to $H_1$, free access to $H_2$ and at most $m$ evaluation sessions $a\mapsto\varphi(a)$, and wins if it outputs correct values of $F$ on $m+1$ pairwise distinct inputs. For all $\varphi$, $q_1$, $m$ and $A$,
--   $$\mathrm{Adv}^{\mathrm{om\text{-}pred}}_{q_1,m}(A)\le\mathrm{Adv}^{\mathrm{ct,gap}}_{q_1+m+1,\,m}(\mathrm{oprfRed}(A))+\frac{m+1}{|Y|},$$
--   where the right-hand advantage is the chosen-target game with the check oracle $(a,b)\mapsto[\varphi(a)=b]$, and $\mathrm{oprfRed}$ is the fixed reduction of the definition file: it programs $H_1$ with its targets, answers $H_2$ from its own table and records the queries, forwards evaluations, and extracts $\varphi(H_1(x_i))$ from the recorded $H_2$ queries with its check oracle.
-- source:
--   Game-based formulation after S. Jarecki, A. Kiayias, H. Krawczyk, Round-Optimal Password-Protected Secret Sharing and T-PAKE in the Password-Only Model, ASIACRYPT 2014, https://eprint.iacr.org/2014/650. JKK14 prove UC security of 2HashDH under a one-more gap Diffie–Hellman assumption; this statement (one-more unpredictability, with this bound) is our formulation, not a theorem of that paper

import Mathlib
import Definitions.hex_cd.hex_93.Def_CityOneMore

namespace CityOneMore

/-- **One-more unpredictability of 2HashDH under the one-more gap assumption (after JKK14;
game-based).** For every secret automorphism `φ` (`φ u = u ^ k`), every `H₁`
budget `q1`, every number `m` of evaluation sessions and every malicious client `A`,
```
Adv^{om-pred}_{2HashDH}(A) ≤ Adv^{ct, gap}_{q1 + m + 1, m}(oprfRed q1 m A) + (m + 1) / |Y|.
```
The reduction `oprfRed` is fixed and makes one evaluation query per session of `A`. -/
theorem oprf_2hashdh {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {X Y : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (φ : G ≃* G) (q1 m : ℕ) (A : OPRFAdv X G Y m) :
    advOPRF φ q1 m A ≤
      advCT true φ (q1 + m + 1) m (oprfRed q1 m A) + (m + 1) / (Fintype.card Y : ℝ) := by
  sorry
end CityOneMore
