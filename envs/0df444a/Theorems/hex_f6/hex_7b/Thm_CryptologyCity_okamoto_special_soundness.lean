-- Prove2me | Theorems.hex_f6.hex_7b.Thm_CryptologyCity_okamoto_special_soundness
-- name    : CryptologyCity.okamoto_special_soundness
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T22:25:07.597627+00:00
-- url     : https://prove2.me/theorems/f67b7900-8de7-5248-9c4e-58866a546203
-- title:
--   Okamoto identification is special sound
-- statement:
--   Let $p$ be prime and let $g$ generate a group $G$ of order $p$. For all $g_2, X, A \in G$ and $e, z_1, z_2, e', z_1', z_2' \in \mathbb Z_p$, if the Okamoto verifier for $(g, g_2, X)$ accepts $(A, e, z_1, z_2)$ and $(A, e', z_1', z_2')$ and $e \ne e'$, then
--   $$X = g^{(z_1 - z_1')(e - e')^{-1}}\, g_2^{(z_2 - z_2')(e - e')^{-1}}.$$
-- source:
--   Cryptology City, DLOG ⇒ Okamoto identification, https://cryptology.city/Reductions/prime-order-dlog-to-okamoto-identification-protocol-oka92 (Notes: two accepting transcripts with a common commitment give a representation of X). Okamoto, CRYPTO 1992, https://doi.org/10.1007/3-540-48071-4_3.

import Definitions.hex_74.hex_6d.Def_CryptologyCity_DLogIdentification
open scoped ENNReal

namespace CryptologyCity

theorem okamoto_special_soundness {G : Type*} [Group G] [DecidableEq G] (g : G) (p : ℕ)
    [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (g₂ X A : G) (e z₁ z₂ e' z₁' z₂' : ZMod p)
    (h₁ : okamotoAccepts g g₂ X A e z₁ z₂ = true) (h₂ : okamotoAccepts g g₂ X A e' z₁' z₂' = true)
    (hne : e ≠ e') :
    X = g ^ ((z₁ - z₁') * (e - e')⁻¹).val * g₂ ^ ((z₂ - z₂') * (e - e')⁻¹).val := by sorry

end CryptologyCity
