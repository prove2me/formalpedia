-- Prove2me | Theorems.hex_f0.hex_24.Thm_FacilityIncompatibilities_UniformMatroid_LS_approx_glue
-- name    : FacilityIncompatibilities.UniformMatroid.LS.approx_glue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:52:35.453706+00:00
-- url     : https://prove2.me/theorems/f024776c-ad60-562e-9758-4fca082284e4
-- title:
--   From the integer local optimum to the $(1+\sqrt2+\varepsilon)$ guarantee
-- statement:
--   For every $\varepsilon>0$ there are integer parameters $a,b,K_c$ ($K_c\ge2$, scaling $\kappa=a/b\approx\sqrt2$) such that for every valid encoded instance $E$ with feasible $V_F$ and matroid $M$: if a facility list $S$ of length $m$ is feasible for the evaluation algorithm and no single toggle is a feasible $(K-1)/K$-improvement of the score, then the output word of $(S,\sigma_S)$ is `encodeSolution` of a feasible solution with
--   $$\mathrm{cost}(S,\sigma_S)\le(1+\sqrt2+\varepsilon)\,\mathrm{OPT}.$$
--   It combines the exactness of the evaluation, the parser and the approximation analysis.
-- source:
--   Wu–Friggstad, Facility Location with Customer Incompatibilities (STOC 2027 submission #664), Theorem 3 (printed p.4) and §2–3; proof of Theorem 3 (§3)

import Definitions.hex_14.hex_3e.Def_FacilityIncompatibilities_UniformMatroid_LSAlgo
set_option autoImplicit false

open FacilityIncompatibilities.UniformMatroid

namespace FacilityIncompatibilities.UniformMatroid.LS

theorem approx_glue (ε : ℝ) (hε : 0 < ε) : ∃ a b Kc : ℕ, 2 ≤ Kc ∧
    ∀ (E : EncodedInstance) (M : Matroid (Fin E.n)), (E.toInstance M).Valid →
      (E.toInstance M).IsFeasible Finset.univ →
      ∀ Sb : List Bool, Sb.length = E.m →
        feasSig (initFromInput a b Kc (encode E)).1
          (evalCand M (initFromInput a b Kc (encode E)).1 Sb).1 = true →
        (∀ c < E.m,
          feasSig (initFromInput a b Kc (encode E)).1
              (evalCand M (initFromInput a b Kc (encode E)).1 (toggle E.m Sb c)).1 = false ∨
            ((initFromInput a b Kc (encode E)).1.K - 1) *
                score a b (initFromInput a b Kc (encode E)).1 Sb
                  (evalCand M (initFromInput a b Kc (encode E)).1 Sb).1 ≤
              (initFromInput a b Kc (encode E)).1.K *
                score a b (initFromInput a b Kc (encode E)).1 (toggle E.m Sb c)
                  (evalCand M (initFromInput a b Kc (encode E)).1 (toggle E.m Sb c)).1) →
        ∃ (S : Finset (Fin E.m)) (σ : Fin E.n → Fin E.m),
          (List.range E.m).map (fun i => Sb.getD i false) ++
              (List.range E.n).flatMap (fun j => QuantumHMMR.natCode
                ((evalCand M (initFromInput a b Kc (encode E)).1 Sb).1.getD j 0)) =
            encodeSolution S σ ∧
          (E.toInstance M).IsFeasibleAssignment S σ ∧
          ENNReal.ofReal ((E.toInstance M).solCost S σ) ≤
            ENNReal.ofReal (1 + Real.sqrt 2 + ε) * (E.toInstance M).OPT := by sorry

end FacilityIncompatibilities.UniformMatroid.LS
