-- Prove2me | Theorems.hex_df.hex_0d.Thm_APSCounting893_Main_canonical_target_shifted_evaluation
-- name    : APSCounting893.Main.canonical_target_shifted_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:28:02.589235+00:00
-- url     : https://prove2.me/theorems/df0d2d3f-6ffb-576f-ae2a-d72d50c79685
-- title:
--   Uniform target-polynomial evaluation at the actual shifted initial root
-- statement:
--   Let $F$ have bit language at counting level $j$ and uniform exponential representation heights. Suppose the dimension $n=m+1$, positive initial degrees, selected tuple code, interpolation integers $a,B$, and addresses of the boxed coefficients of a target polynomial $p$ are given by ordinary polynomial-time machines. All queried coefficient denominators are positive.
--
--   There is a total positive-denominator oracle $G$ with uniform exponential heights such that
--   $$\operatorname{Bits}(G)\in C_{j+50987}P,\qquad G(1^{25}x)=F(x).$$
--   On every valid selected tuple with $n\le |x|$, and every polynomial whose support exponents are less than $B$, the designated node computes
--   $$G_{\mathrm{value}}(x)=p\bigl((a^{B^{i+1}}+r_i)_{i<n}\bigr),$$
--   where $r$ is the actual coefficient-vector initial root determined by the canonical degree blocks and the decoded mixed-radix tuple.
--
--   The root coordinates and shifted interpolation point are computed from native degree and tuple data. The only target-polynomial data supplied are its actual boxed coefficients; neither a root-value nor a target-evaluation oracle is assumed. This supplies the target-system values in the normalized homotopy.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.4 for initial roots, and Lemma 5.10, printed pp. 37–38 (PDF pp. 39–40), evaluating the actual initial equations at x+r and constructing the normalized system. The Kronecker evaluation implements Lemmas 3.3–3.4, printed pp. 20–21 (PDF pp. 22–23). https://arxiv.org/pdf/2602.17904. Supports the actual normalized coefficient construction for STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.canonical_target_shifted_evaluation
    (F m T B a : Word → ℕ) (degree : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen : Word × ℕ → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits encNat) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits encNat) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits encNat) encBits)
    (hCoeffPositive : ∀ x i,0 < F (coeffDen (x,i))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+50987) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 25 true++x)=F x) ∧
      ∀ (x : Word) (hLength : m x+1 ≤ x.length)
        (hPositiveDegrees : ∀ i : Fin (m x+1),0 < degree (x,i.val))
        (hTuple : T x < ∏ i : Fin (m x+1),degree (x,i.val))
        (p : MvPolynomial (Fin (m x+1)) ℚ),
        (∀ e∈p.support,∀ i,e i < B x) →
        (∀ t : Fin ((B x)^(m x+1)),
          (if (F (coeffSign (x,t.val))).testBit 0 then -(F (coeffMag (x,t.val)) : ℚ)
            else (F (coeffMag (x,t.val)) : ℚ))/(F (coeffDen (x,t.val)) : ℚ)=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/(B x)^i.val%B x))) →
        let u:=(finPiFinEquiv (n:=fun i : Fin (m x+1)=>degree (x,i.val))).symm ⟨T x,hTuple⟩
        let d : ℕ → ℕ:=fun i=>degree (x,i)
        let r:=initialRootCoordinates (fun i : Fin (m x+1)=>
          ((degreeOffset d i.val+(u i).val+1 : ℕ) : ℚ))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun i : Fin (m x+1)=>(a x : ℚ)^((B x)^(i.val+1))+r i) p := by sorry
