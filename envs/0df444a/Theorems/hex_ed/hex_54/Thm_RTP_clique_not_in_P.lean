-- Prove2me | Theorems.hex_ed.hex_54.Thm_RTP_clique_not_in_P
-- name    : RTP.clique_not_in_P
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T14:09:18.115802+00:00
-- url     : https://prove2.me/theorems/ed541dd3-1023-5a6d-91f4-3fd4e4255a97
-- title:
--   CLIQUE is not decidable in deterministic polynomial time (equivalently, $\mathrm{P} \ne \mathrm{NP}$)
-- statement:
--   **The open-problem goal of this mission.** The CLIQUE language `RTP.CliqueLanguage`, under the fixed adjacency-matrix encoding, is not decidable in deterministic polynomial time: `¬ RTP.InP RTP.CliqueLanguage`.
--
--   Since CLIQUE is NP-complete (Karp 1972) and NP-complete problems are decidable in polynomial time iff P = NP, this single statement is equivalent to P ≠ NP — the unconditional superpolynomial worst-case lower bound the mission asks for. A disproof — an exhibited machine deciding `RTP.CliqueLanguage` within `n ^ c` steps for some constant `c` — is an equally legitimate resolution and would prove P = NP.
-- source:
--   Open problem (equivalent to P ≠ NP; CLIQUE is NP-complete by Karp 1972). R. M. Karp, "Reducibility among combinatorial problems", Complexity of Computer Computations, Plenum Press (1972), 85-103, https://doi.org/10.1007/978-1-4684-2001-2_9. S. A. Cook, "The complexity of theorem-proving procedures", STOC 1971, 151-158, https://doi.org/10.1145/800157.805047.

import Definitions.hex_f8.hex_ed.Def_RTP_Complexity

namespace RTP

/-- **The open-problem goal of this mission.** The CLIQUE problem, under the fixed
adjacency-matrix encoding `RTP.CliqueLanguage`, is not decidable in deterministic
polynomial time: there is no Turing machine deciding the language within `n ^ c` steps
for any constant `c`. Since CLIQUE is NP-complete (Karp 1972) and is decidable in
polynomial time iff P = NP, this statement is equivalent to P ≠ NP; it is precisely the
unconditional superpolynomial worst-case lower bound the mission asks for. A proof of
the negation — a polynomial-time decider for `RTP.CliqueLanguage` — would equally
resolve the problem. -/
theorem clique_not_in_P : ¬ InP CliqueLanguage := by
  sorry

end RTP
