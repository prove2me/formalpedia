-- Prove2me | Theorems.hex_f8.hex_36.Thm_NotMicrocrypt_lemma_3_6
-- name    : NotMicrocrypt.lemma_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:04.753609+00:00
-- url     : https://prove2.me/theorems/f836d6b3-0283-5faf-b7c1-8ef2c7507ceb
-- title:
--   Lemma 3.6 (Total variation versus Hellinger distance) — $\mathrm{TV}(P,Q)\le H(P,Q)$
-- statement:
--   For probability distributions $P,Q$ on the same finite set, $\mathrm{TV}(P,Q)\le H(P,Q)$, where $\mathrm{TV}=\frac12\sum|P-Q|$ and $H=(\sum(\sqrt P-\sqrt Q)^2)^{1/2}$.
--
--   Prior art: the published `FoundationsRL.DECLower.sq_tvDist_le_hellingerSq_le_klDiv` is a measure-theoretic statement, $D_{TV}^2\le D_H^2\le\mathrm{KL}$, about other definitions, so this lemma is stated locally.
--
--   Differences from the source: none.
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Lemma 3.6, p. 13

import Mathlib
import Definitions.hex_6c.hex_4b.Def_NotMicrocrypt_Dist

open scoped BigOperators Matrix ComplexOrder

namespace NotMicrocrypt

/-- **Lemma 3.6 (Total variation versus Hellinger distance)**, arXiv:2609.30253v1, p. 13. For
probability distributions `P, Q` on the same finite set, `TV(P, Q) ≤ H(P, Q)` (Hellinger distance
without the factor `1/2`). -/
theorem lemma_3_6 {X : Type} [Fintype X] (P Q : X → ℝ) (hP : IsDist P) (hQ : IsDist Q) :
    tv P Q ≤ hell P Q := by sorry

end NotMicrocrypt
