-- Prove2me | Theorems.hex_df.hex_06.Thm_GEPPGrowth_Main_proposition_4_16_all_d
-- name    : GEPPGrowth.Main.proposition_4_16_all_d
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T15:23:04.874147+00:00
-- url     : https://prove2.me/theorems/df06c22d-b96b-569b-9519-8593feaad4fb
-- title:
--   Proposition 4.16 in every dimension — Exact determinant update and control
-- statement:
--   This is Proposition 4.16 of the paper with the smallest dimension included: the active block may be $1\times1$ (in the paper's notation, $d=1$, which the range $1\le k\le n-1$ excludes). It was noted by domodus, who proved the original statement, that the lower bound on the dimension is not used.
--
--   All vector norms are Euclidean and $\succeq$ denotes symmetric positive semidefinite difference. Let $d\ge1$, let $\Sigma$ be a $d\times d$ positive definite matrix and let $y\ne0\in\mathbb R^d$ be any vector.
--
--   • Let $i$ be a coordinate with $|y[i]|=\max_j|y[j]|$.
--   • Set $r=y/y[i]$.
--   • Set $\Sigma^{+}=\Pi_1P_{1,i}(I_d-re_i^\top)\Sigma(I_d-e_ir^\top)P_{1,i}^\top\Pi_1^\top$.
--
--   Then
--
--   $$
--   \det(\Sigma^{+})=\det(\Sigma)\cdot\left(r^\top\Sigma^{-1}r\right),
--   $$
--
--   and if moreover $\Sigma\succeq I_d$, then
--
--   $$
--   \det(\Sigma^{+})\le d\cdot\det(\Sigma).
--   $$
--
--   For $d=1$ the updated matrix is the empty matrix, whose determinant is $1$, and the identity reads $1=\Sigma\cdot\Sigma^{-1}$.
--
--   This supplies the exact deterministic determinant update and its dimension-factor bound.
--
--   Differences from the source:
--   - encoding: 1-based finite matrix and vector coordinates → zero-based Fin coordinates and explicitly translated dimensions; reason: a relabeling of every source instance; all arithmetic exponents remain real
--   - encoding: any maximizing pivot coordinate, including ties → a free pivot coordinate with the explicit absolute-maximizer predicate; reason: retains the deterministic source claims on tied vectors as well as the concrete algorithm convention
--   - strengthening: the lower bound on the dimension (formally `1 ≤ d` for a block of size `d+1`) is dropped; reason: the published proof of the original statement does not use it
-- source:
--   Daniel Spielman, Xifan Yu, STOC 2027 submission #1176 (October 2026), Proposition 4.16, printed p.15, PDF p.16 (variant without the dimension hypothesis)

import Definitions.hex_33.hex_eb.Def_GEPPGrowth_Main_Process
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix
noncomputable section

namespace GEPPGrowth.Main

/-- Proposition 4.16, printed p.15 / PDF p.16. Full identity and Loewner consequence for every maximizing pivot, not only the smallest-index convention. Variant without the hypothesis `1 ≤ d`. -/
theorem proposition_4_16_all_d (d : ℕ) (S : Mat (d+1))
    (hS : S.PosDef) (y : Vec (d+1)) (hy : y ≠ 0)
    (i : Fin (d+1)) (hi : IsMaxPivot y i) :
    (updateAt S y i).det = S.det * (ratiosAt y i ⬝ᵥ (S⁻¹ *ᵥ ratiosAt y i)) ∧
    ((S-1).PosSemidef → (updateAt S y i).det ≤ ((d+1:ℕ):ℝ) * S.det) := by sorry

end GEPPGrowth.Main
