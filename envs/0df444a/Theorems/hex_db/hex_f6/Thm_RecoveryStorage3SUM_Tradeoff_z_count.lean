-- Prove2me | Theorems.hex_db.hex_f6.Thm_RecoveryStorage3SUM_Tradeoff_z_count
-- name    : RecoveryStorage3SUM.Tradeoff.z_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:21:14.471931+00:00
-- url     : https://prove2.me/theorems/dbf6a9be-3782-5d48-96b2-82cde66b1339
-- title:
--   Claim 4.9: $z_j(c)\ge\mathrm{count}(c)$, with equality in a clean full recovery
-- statement:
--   Claim 4.9 (counting step), Section 4.3, p.13.
--
--   Fix a target $c$ and a run with prime $p$, and let $r=c\bmod p$. Let $Q$ be the set of pairs $(a,b)\in A'\times B'$ in the class of $r$, so that $\mathrm{cong}(r)=|Q|$, and write $\mathrm{count}(c)=|\{x\in Q: x_1+x_2=c\}|$. Let $\mathrm{out}$ be the output of $\mathrm{Recover}(r)$, let $C^\star$ be the marked set, and set
--
--   $$z=|Q|-\bigl|\{x\in\mathrm{out}\cap Q:\ x_1+x_2\ne c\}\bigr|.$$
--
--   1. Always, $z\ge\mathrm{count}(c)$.
--   2. Suppose $\mathrm{out}=M_r$, every pair of $Q$ with unmarked sum lies in $M_r$, and the run is clean for $c$ (every marked sum occurring in $Q$ equals $c$). Then $z=\mathrm{count}(c)$.
--
--   This is why the answer rule ($\texttt{yes}$ iff $\min_j z_j(c)>0$) never gives a wrong $\texttt{no}$, and why a clean run that recovers all of $M_r$ is exact.
--
--   **Formalization Note** $Q$, $M_r$ and $\mathrm{out}$ are arbitrary finite sets of integer pairs, and the subtraction is truncated subtraction of natural numbers. It never truncates, since the subtracted set is contained in $Q$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.3, Claim 4.9 and its proof, p.13

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Claim 4.9 (counting step), p.13. `Q` is the set of pairs of `A' × B'` in the class of `r`
(so `cong(r) = |Q|`), `out` is the output of `Recover(r)`, and
`z = |Q| - |{x ∈ out ∩ Q : x₁ + x₂ ≠ c}|`. Then `z ≥ count(c)`; and if `out = M_r`, every
unmarked pair of `Q` lies in `M_r`, and the run is clean for `c`, then `z = count(c)`. -/
theorem z_count (Q M out : Finset (ℤ × ℤ)) (Cs : Finset ℤ) (c : ℤ) :
    (Q.filter (fun x => x.1 + x.2 = c)).card ≤
      Q.card - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card ∧
    ((out = M) → (∀ x ∈ Q, x.1 + x.2 ∉ Cs → x ∈ M) →
      (∀ x ∈ Q, x.1 + x.2 ∈ Cs → x.1 + x.2 = c) →
      Q.card - ((out ∩ Q).filter (fun x => x.1 + x.2 ≠ c)).card =
        (Q.filter (fun x => x.1 + x.2 = c)).card) := by sorry

end RecoveryStorage3SUM.Tradeoff
