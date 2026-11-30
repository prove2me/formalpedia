-- Prove2me | Theorems.hex_e6.hex_d8.Thm_CryptologyCity_schnorr_commitment_uniform
-- name    : CryptologyCity.schnorr_commitment_uniform
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T22:25:07.09745+00:00
-- url     : https://prove2.me/theorems/e6d894dc-606a-5841-9415-6f04080a6bab
-- title:
--   Schnorr commitments are uniform: $\Pr[a = a_0] = 1/p$
-- statement:
--   Let $p$ be prime and let $g$ generate a finite group $G$ of order $p$. For every nonempty $C$, every $x \in \mathbb Z_p$ and every $a_0 \in G$, the commitment $a$ of an honest transcript for $x$ satisfies $\Pr[a = a_0] = 1/p$.
-- source:
--   Cryptology City, Schnorr identification ⇒ non-trivial canonical identification, https://cryptology.city/Reductions/schnorr-identification-protocol-to-non-trivial-canonical-identification-scheme (non-trivial, since a is uniform in the group of prime order p).

import Definitions.hex_74.hex_6d.Def_CryptologyCity_DLogIdentification
open scoped ENNReal

namespace CryptologyCity

theorem schnorr_commitment_uniform {G : Type*} [Group G] [Fintype G] (g : G) (p : ℕ)
    [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p)) (hC : C.Nonempty)
    (x : ZMod p) (a : G) :
    (schnorrHonestTranscript g p C hC x).map Prod.fst a = (p : ℝ≥0∞)⁻¹ := by sorry

end CryptologyCity
