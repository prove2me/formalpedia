-- Prove2me | Theorems.hex_e5.hex_ad.Thm_CitySE_mte_not_cca
-- name    : CitySE.mte_not_cca
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:06:11.339985+00:00
-- url     : https://prove2.me/theorems/e5add296-c223-5557-b886-b5c1936355e5
-- title:
--   MAC-then-Encrypt is not generically IND-CCA secure
-- statement:
--   Let $\mathrm{Sc}$ be perfectly correct, let $\mathrm{Mac}$ be any MAC on $X$ whose honest tags verify (for instance any SUF-CMA secure MAC), let $e:X\times T\simeq M$, assume nonempty key and coin spaces, and let $m_0\ne m_1$, $q_E\ge1$, $q_D\ge1$. Then:
--   1. `padBit Sc` is perfectly correct;
--   2. for every IND-CPA adversary $A$, $\mathrm{Adv}^{\mathrm{cpa}}_{\mathrm{padBit}(\mathrm{Sc})}(A)=\mathrm{Adv}^{\mathrm{cpa}}_{\mathrm{Sc}}(\mathrm{padRed}(A))$, so `padBit Sc` is exactly as IND-CPA secure as $\mathrm{Sc}$;
--   3. the fixed attack `mteAtk` has IND-CCA advantage exactly $1$ against $\mathrm{MtE}(\mathrm{padBit}(\mathrm{Sc}),\mathrm{Mac},e)$: it obtains the challenge $(c,0)$ for $(m_0,m_1)$, asks for the decryption of the different ciphertext $(c,1)$, and outputs $1$ iff the answer is $m_1$.
--
--   So IND-CPA encryption plus a secure MAC does not make MAC-then-Encrypt IND-CCA in general.
-- source:
--   Bellare, Namprempre, Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm, ASIACRYPT 2000, https://eprint.iacr.org/2000/025; Krawczyk, The Order of Encryption and Authentication for Protecting Communications (or: How Secure is SSL?), CRYPTO 2001, https://eprint.iacr.org/2001/045

import Definitions.hex_dc.hex_5e.Def_CitySE

namespace CitySE

open CityEtM

/-- **MAC-then-Encrypt is not generically IND-CCA** (Bellare–Namprempre 2000; Krawczyk
2001). Let `Sc` be perfectly correct, let `Mac` be any MAC on `X` whose honest tags verify
(in particular any strongly unforgeable one), and let `m₀ ≠ m₁`. Then `padBit Sc` is
perfectly correct and exactly as IND-CPA secure as `Sc` (via the fixed reduction `padRed`),
yet with one encryption and one decryption query the attack `mteAtk` has IND-CCA advantage
`1` against `MtE (padBit Sc) Mac e`. -/
theorem mte_not_cca (Sc : SE) {X : Type} [DecidableEq X] (Mac : MAC X)
    (e : X × Mac.T ≃ Sc.M) [Nonempty Sc.K] [Nonempty Sc.ρ] [Nonempty Mac.Kt]
    (hSE : ∀ k m r, Sc.dec k (Sc.enc k m r) = some m)
    (hMAC : ∀ kt m, Mac.vrfy kt m (Mac.tag kt m) = true)
    (m₀ m₁ : X) (hne : m₀ ≠ m₁) (qE qD : ℕ) (hE : 1 ≤ qE) (hD : 1 ≤ qD) :
    (∀ k m r, (padBit Sc).dec k ((padBit Sc).enc k m r) = some m) ∧
    (∀ A, advCPA (padBit Sc) qE A = advCPA Sc qE (padRed Sc A)) ∧
    advCCA (MtE (padBit Sc) Mac e) qE qD (mteAtk Sc Mac e m₀ m₁) = 1 := by sorry

end CitySE
