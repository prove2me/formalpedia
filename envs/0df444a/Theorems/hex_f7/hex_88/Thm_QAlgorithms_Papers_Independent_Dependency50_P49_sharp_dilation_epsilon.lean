-- Prove2me | Theorems.hex_f7.hex_88.Thm_QAlgorithms_Papers_Independent_Dependency50_P49_sharp_dilation_epsilon
-- name    : QAlgorithms.Papers.Independent.Dependency50.P49.sharp_dilation_epsilon
-- status  : Open
-- author  : @Max Petersen
-- created : 2026-12-10T17:32:55.967585+00:00
-- url     : https://prove2.me/theorems/f788b060-fe19-534d-89e7-c281353c60f1
-- title:
--   Sharp sqrt-cb common Stinespring dilation (epsilon form), P49 defs
-- statement:
--   Let $T_1,T_2$ be unital completely positive maps (quantum channels in Heisenberg picture) between finite matrix algebras. This is the sharp Kretschmann-Schlingemann-Werner continuity bound in epsilon form: for every $\varepsilon>0$ there is a common finite environment of dimension $e>0$ and Stinespring isometries $V_1,V_2$ for the Schroedinger dual channels $\mathrm{traceDual}(T_i)$ in the P71 sense ($V_i^\ast V_i=1$ and $\mathrm{Tr}_E[V_i X V_i^\ast]=\mathrm{traceDual}(T_i)(X)$) such that the operator norm of $V_1-V_2$ is at most $\sqrt{\|T_1-T_2\|_{cb}}+\varepsilon$, where the completely bounded norm is the P50 supremum over all finite ancillas at $p=\top$ (operator norm). This is the dimension-free square-root bound asserted in KSW (quant-ph/0605009), with no factor depending on the input dimension.
-- source:
--   Kretschmann, Schlingemann, Werner, The information disturbance tradeoff and the continuity of Stinespring's representation, arXiv:quant-ph/0605009v1, Theorem 1 / Proposition 5, pp.5-8.

import Definitions.hex_93.hex_69.Def_QAlgorithms_Papers_Independent_Dependency50_P49
noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder Kronecker Topology ENNReal
open Filter
open QAlgorithms.Papers.Independent.Information100.P75 (Mat)
open QAlgorithms.Papers.Independent.Information100.P30 (MatrixMap)
open QAlgorithms.Papers.Independent.Information100.P50 (coefficientMap)
open QAlgorithms.Papers.Independent.Information100.P08 (maximallyMixed)
namespace QAlgorithms.Papers.Independent.Dependency50.P49
attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq

theorem sharp_dilation_epsilon {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (T1 T2 : MatrixMap (Fin b) (Fin a))
    (hT1 : IsQuantumChannel T1) (hT2 : IsQuantumChannel T2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (e : ℕ), 0 < e ∧ ∃ V1 V2 : Matrix (Fin b × Fin e) (Fin a) ℂ,
      QAlgorithms.Papers.Independent.Information100.P71.IsStinespring (traceDual T1) V1 ∧
      QAlgorithms.Papers.Independent.Information100.P71.IsStinespring (traceDual T2) V2 ∧
      specNorm (V1 - V2) ≤ Real.sqrt (QAlgorithms.Papers.Independent.Information100.P50.cbNorm (⊤ : ℝ≥0∞) (T1 - T2)) + ε := by sorry
end QAlgorithms.Papers.Independent.Dependency50.P49
end
