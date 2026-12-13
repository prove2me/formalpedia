-- Prove2me | Theorems.hex_eb.hex_33.Thm_RTP_erdos_probabilistic_lower
-- name    : RTP.erdos_probabilistic_lower
-- status  : Proved
-- author  : @LG
-- created : 2026-12-06T15:20:53.367329+00:00
-- url     : https://prove2.me/theorems/eb3387e9-4491-5e97-a746-8a64549e8ea1
-- title:
--   Erdős (1947): $R(k,k) > 2^{k/2}$ via the probabilistic method
-- statement:
--   **Milestone 2.** For every `k ≥ 2` there exists a graph on $2^{\lfloor k/2 \rfloor}$ vertices with no clique on `k` vertices and no independent set on `k` vertices: `∃ G : SimpleGraph (Fin (2 ^ (k / 2))), RTP.IsRamseyGraph k G`.
--
--   This is the founding theorem of the probabilistic method, obtained by drawing a graph from the $G(n, 1/2)$ random process: with positive probability no $k$-clique or $k$-independent-set appears. It is the statement that the random graph process produces extremal objects — the pillar of the mission question concerning random graph processes.
-- source:
--   P. Erdos, "Some remarks on the theory of graphs", Bulletin of the American Mathematical Society 53 (1947), 292-294, https://doi.org/10.1090/S0002-9904-1947-08785-1.

import Definitions.hex_07.hex_6c.Def_RTP_Ramsey

namespace RTP

/-- **Erdős (1947): the probabilistic-method lower bound on diagonal Ramsey numbers.**
For every `k ≥ 2` there is a graph on $2^{\lfloor k/2 \rfloor}$ vertices with no clique
on `k` vertices and no independent set on `k` vertices; equivalently,
$R(k,k) > 2^{k/2}$. The founding result of the probabilistic method: a randomly drawn
graph (the $G(n, 1/2)$ process) has the Ramsey property with positive probability. -/
theorem erdos_probabilistic_lower (k : ℕ) (hk : 2 ≤ k) :
    ∃ G : SimpleGraph (Fin (2 ^ (k / 2))), IsRamseyGraph k G := by
  sorry

end RTP
