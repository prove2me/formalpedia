-- Prove2me | Theorems.hex_f9.hex_4e.Thm_RecoveryStorage3SUM_Tradeoff_cap_output
-- name    : RecoveryStorage3SUM.Tradeoff.cap_output
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:32:54.708413+00:00
-- url     : https://prove2.me/theorems/f94ee41a-dcbd-58ac-bd2f-28a43a235053
-- title:
--   Algorithm 2: the reading cap is inactive when at most $L$ values are read
-- statement:
--   The reading cap of Recover, Algorithm 2 (line 7), Sections 3.2 and 4.2, pp.9 and 12–13.
--
--   Let $\rho$ be the list of pairs that the expansion step of $\mathrm{Recover}(r)$ would read, in order, and let $P$ be the emission test ($a+b\notin C^\star$). Without the cap the output is $\mathrm{filter}_P(\rho)$. With the cap, which stops once more than $L$ values have been read, the output is $\mathrm{filter}_P(\mathrm{take}_L\,\rho)$. Then
--
--   1. $\mathrm{filter}_P(\mathrm{take}_L\,\rho)$ is a sublist of $\mathrm{filter}_P(\rho)$;
--   2. if $|\rho|\le L$, then $\mathrm{filter}_P(\mathrm{take}_L\,\rho)=\mathrm{filter}_P(\rho)$.
--
--   Part 2 is how the proof of Lemma 4.10 uses Lemma 4.8. In a clean run with $|M_r|\le2n^\delta\log^2 n$ the expansion reads at most $L$ values, so the cap does not stop it before every bucket $B_{(r-a)\bmod p}$ is read in full. The cap itself guarantees the worst-case query time.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Algorithm 2 line 7 (p.9), Lemma 4.8 (p.12) and proof of Lemma 4.10 ('By Lemma 4.8 the cap does not stop it before the set is read in full'), p.13

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Algorithm 2, line 7 (reading cap), with Lemmas 4.8 and 4.10, pp.9, 12–13: if the expansion
would read the pairs `reads` in order and emits those satisfying `P` (unmarked sum), the capped
run (stop after `L` reads) emits a sublist of the uncapped output, and exactly the uncapped output
whenever at most `L` values are read. -/
theorem cap_output (reads : List (ℤ × ℤ)) (L : ℕ) (P : ℤ × ℤ → Bool) :
    ((reads.take L).filter P).Sublist (reads.filter P) ∧
      (reads.length ≤ L → (reads.take L).filter P = reads.filter P) := by sorry

end RecoveryStorage3SUM.Tradeoff
