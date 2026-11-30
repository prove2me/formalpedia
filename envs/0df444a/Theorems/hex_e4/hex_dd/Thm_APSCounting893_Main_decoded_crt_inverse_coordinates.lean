-- Prove2me | Theorems.hex_e4.hex_dd.Thm_APSCounting893_Main_decoded_crt_inverse_coordinates
-- name    : APSCounting893.Main.decoded_crt_inverse_coordinates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:54:42.38213+00:00
-- url     : https://prove2.me/theorems/e4dd8bd6-65f3-5788-a87f-a07ab405cdc4
-- title:
--   Uniform decoded residues and inverse coordinates for CRT reconstruction
-- statement:
--   Let $S_B$ be the odd primes at most $B$, and let $C_{B,p}$ be the product of the members other than $p$. Suppose one polynomial-length integer graph $H\in C_jP$ supplies original residues $F(x)\bmod p$, actual cofactor residues $C_{B,p}\bmod p$, and an exact basis-membership indicator through native polynomial-time query maps.
--
--   There is one polynomial-length graph $K\in C_{j+11}P$ retaining every preceding value and returning zero outside the basis. At every $p\in S_B$, native decoding with a fixed polynomial width $W$ gives
--   $$
--   \operatorname{field}_1(K)=F(x)\bmod p,\qquad
--   \operatorname{field}_2(K)=C_{B,p}\bmod p,
--   $$
--   $$
--   0\le\operatorname{field}_3(K)<p,\qquad
--   (C_{B,p}\bmod p)\operatorname{field}_3(K)\equiv1\pmod p.
--   $$
--   The packed value is positive. The first two fields are residues modulo $2^W$, and the last field is the remaining quotient. All clocks and widths are fixed before queries.
--
--   The field identities make the packed certificate usable directly by native arithmetic bit computations. They include the width bounds needed to justify decoding, rather than specifying only an equality with an encoded tuple.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, Section 4, CRT cofactor inverses and proof of Lemma 4.3, pp. 9–10, https://www.cs.rutgers.edu/~allender/papers/division.pdf. This uniform implicit implementation supports Agarwal–Hari–Pandey–Shukla submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_fc.hex_f9.Def_APSCounting893_Main_CRTIntegerPacking
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.decoded_crt_inverse_coordinates (H F : Word → ℕ) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (deltaA : Word × ℕ → Word)
    (hdeltaA : ComputableTidilyInPolyTime deltaA (encPair encBits encNat) encBits)
    (hResidue : ∀ x p,p.Prime → H (deltaA (x,p))=F x%p)
    (hCofactor : ∀ B p,p.Prime →
      H (true::pairWord (true::false::pairWord B.bits p.bits) p.bits)=crtOddPrimeCofactor B p%p)
    (deltaP : ℕ × ℕ → Word)
    (hdeltaP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits)
    (hPrime : ∀ B p,H (deltaP (B,p))=if p.Prime ∧ p≠2 ∧ p≤B then 1 else 0) :
    ∃ (K : Word → ℕ) (u v a b : ℕ),
      AtCHLevel (j+11) (NaturalGraphLanguage K) ∧
      (∀ x,(K x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,K (true::x)=H x) ∧
      (∀ x B p,¬(p.Prime ∧ p≠2 ∧ p≤B) → K (false::pairWord x (pairWord B.bits p.bits))=0) ∧
      (∀ x B p,p.Prime → p≠2 → p≤B →
        let z := false::pairWord x (pairWord B.bits p.bits)
        let W := polyBound u v z.length
        crtPackA W (K z)=F x%p ∧
          crtPackC W (K z)=crtOddPrimeCofactor B p%p ∧
          crtPackH W (K z)<p ∧
          ((crtOddPrimeCofactor B p%p)*crtPackH W (K z))%p=1 ∧ 0<K z) := by sorry
