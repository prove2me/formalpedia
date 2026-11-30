-- Prove2me | Theorems.hex_e3.hex_53.Thm_MajorityDepthThree_Exact_Cover_restrict_IH
-- name    : MajorityDepthThree.Exact.Cover.restrict_IH
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:19.435186+00:00
-- url     : https://prove2.me/theorems/e3538e43-156b-4d49-a75a-36a79c6662ba
-- title:
--   Induction hypothesis applied to a restricted formula
-- statement:
--   Assume $\mathrm{IH}(|V|)$. Let $F$ be a valid monotone CNF of width at most three on $V$ and $\rho$ a restriction with nonempty support whose extra clauses are monotone of width at most three. Then the restricted formula $F[\rho]$ on $V\setminus\operatorname{supp}(\rho)$ satisfies
--
--   $$C_{\mathcal T(F[\rho])}\le b(k_\rho)\,p^{|V\setminus\operatorname{supp}(\rho)|},$$
--
--   where $k_\rho$ is the number of 2-clauses of $F[\rho]$. This packages the inductive hypothesis for use on residual formulas.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.16, Theorem 5.15 (induction hypothesis)

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem restrict_IH {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (ρ : Restriction V) (hne : ρ.support.Nonempty) (hem : Monotone ρ.extra)
    (hew : Width 3 ρ.extra) :
    coverValue (transversals (V \ ρ.support) (restrictCNF F ρ)) r q ≤
      coverBudget (twoClauseCount (restrictCNF F ρ)) * p ^ (V \ ρ.support).card := by sorry

end MajorityDepthThree.Exact.Cover
