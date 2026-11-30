-- Prove2me | Theorems.hex_fc.hex_18.Thm_APSCounting893_Main_indexed_shifted_kronecker_point_powers_with_retained_oracle
-- name    : APSCounting893.Main.indexed_shifted_kronecker_point_powers_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:01:30.383632+00:00
-- url     : https://prove2.me/theorems/fc189735-0411-4269-99e1-bde28aa21837
-- title:
--   Uniform indexed shifted Kronecker points retaining the existing oracle
-- statement:
--   Let $F$ be a natural-number oracle with bit language at counting level $j$ and uniform exponential representation heights. Let $B(x)$ and $a(x)$, and a coordinate-index map $I(x,i)$, be native binary polynomial-time functions. Suppose three native address functions select the magnitude, sign bit and positive denominator of rational coordinates $r_i(x)$ from the existing oracle.
--
--   There is one oracle $G$, with positive rational-node denominators and a uniform exponential height bound, such that
--   $$\operatorname{Bits}(G)\in C_{j+8888}P,\qquad G(1^7x)=F(x).$$
--   For an explicitly framed coordinate query $w$, whose decoded root word is $x$ and index is $i$ with $I(x,i)\le|x|$, the designated output node represents exactly
--   $$a(x)^{B(x)^{I(x,i)}}+r_i(x).$$
--
--   The magnitude, sign and denominator addresses may refer to different retained components of the original oracle. This constructs the actual shifted evaluation points required by the homotopy substitution $x\mapsto x+r$, including coordinates with exponentially long representations.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.8 and Lemma 5.10, printed pp. 36–38 (PDF pp. 38–40), specifically the shifted system h(t,x+r), together with the Kronecker evaluation in Lemma 3.3 and rational simulation in Lemma 6.1, https://arxiv.org/pdf/2602.17904. The explicit hierarchy increase and retained oracle are formal implementation details. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.indexed_shifted_kronecker_point_powers_with_retained_oracle
    (F B a : Word → ℕ) (index : Word × ℕ → ℕ)
    (rootMag rootSign rootDen : Word × ℕ → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hIndex : ComputableTidilyInPolyTime index (encPair encBits encNat) encNat)
    (hRootMag : ComputableTidilyInPolyTime rootMag (encPair encBits encNat) encBits)
    (hRootSign : ComputableTidilyInPolyTime rootSign (encPair encBits encNat) encBits)
    (hRootDen : ComputableTidilyInPolyTime rootDen (encPair encBits encNat) encBits)
    (hRootPositive : ∀ x i,0 < F (rootDen (x,i))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+8888) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 7 true++x)=F x) ∧
      ∀ w,index (unframe w,ofBits (dropFrame w)) ≤ (unframe w).length →
        rationalNodeValue G (encPair encBits (encList encNat) (w,[]))=
          (a (unframe w) : ℚ)^(B (unframe w)^index (unframe w,ofBits (dropFrame w)))+
          (if (F (rootSign (unframe w,ofBits (dropFrame w)))).testBit 0 then
            -(F (rootMag (unframe w,ofBits (dropFrame w))) : ℚ)
            else (F (rootMag (unframe w,ofBits (dropFrame w))) : ℚ))/
              (F (rootDen (unframe w,ofBits (dropFrame w))) : ℚ) := by sorry
