-- Prove2me | Theorems.hex_f8.hex_c8.Thm_CryptologyCity_kr00_collision_resistance
-- name    : CryptologyCity.kr00_collision_resistance
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T21:03:37.21578+00:00
-- url     : https://prove2.me/theorems/f8c8c880-c947-5975-a941-ab0949456470
-- title:
--   KR00 collision resistance from DLOG: $\mathrm{Adv}^{\mathrm{cr}}_{\mathcal A} \le \mathrm{Adv}^{\mathrm{dl}}_{\mathcal B}$
-- statement:
--   Let $p$ be prime and let $g$ generate a group $G$ of order $p$. For every collision finder $\mathcal A$ against the KR00 chameleon hash, whose key is $h = g^x$ for $x$ uniform in $\mathbb Z_p^*$, define the DLOG adversary $\mathcal B(X)$. It outputs $0$ if $X = 1$, and otherwise runs $\mathcal A(X)$ and outputs $(m - m')(r' - r)^{-1}$, computed from $\mathcal A$'s output $((m, r), (m', r'))$. Then
--   $$\mathrm{Adv}^{\mathrm{cr}}_{\mathcal A} \le \mathrm{Adv}^{\mathrm{dl}}_{\mathcal B}.$$
-- source:
--   Cryptology City, DLOG ⇒ Chameleon hash (Krawczyk–Rabin), https://cryptology.city/Reductions/prime-order-dlog-to-chameleon-hash-function-kr00 (Sketch: on DLOG challenge X the reduction outputs 0 if X = 1, and otherwise sets h = X). Collision game: https://cryptology.city/Primitives/chameleon-hash-function#collision-resistance.

import Definitions.hex_a1.hex_be.Def_CryptologyCity_DLogCommitments
open scoped ENNReal

namespace CryptologyCity

theorem kr00_collision_resistance {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ)
    [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (A : KR00Adversary G p) :
    kr00CollisionAdv g p A ≤
      dlogAdv g p (fun X => if X = 1 then PMF.pure 0 else
        (A X).map fun out => (out.1.1 - out.2.1) * (out.2.2 - out.1.2)⁻¹) := by sorry

end CryptologyCity
