-- Prove2me | Theorems.hex_f0.hex_0e.Thm_MindUploadLiterature_Constraints_unique_solvability
-- name    : MindUploadLiterature.Constraints.unique_solvability
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:18:53.663399+00:00
-- url     : https://prove2.me/theorems/f00efcbd-fd67-540c-95ec-e14e2bd5a31a
-- title:
--   MLF03-G1 Necessary and sufficient conditions for a unique solution for every right-hand side
-- statement:
--   Fix finite dimensions $e,n,m$ and positive weights. The necessary and sufficient conditions for $Lx+C^{\mathsf T}\lambda=f,\ Cx=d$ to have a unique solution $(x,\lambda)$ for every right-hand side $(f,d)$ are that $C^{\mathsf T}$ is injective and $\ker B\cap\ker C=\{0\}$. Zero dimensions are included. This is stronger than solvability for a single given right-hand side.
-- source:
--   追加定式化 MLF03。動機：Sairanen (2026), From nodes to pathways, Theoryの式(3)・制約付きMNA、およびValidation and Limitations pp.934–935, https://doi.org/10.1162/NETN.a.589 。一般化した有限Gram行列と制約行列についての演習仕様であり、原著の実証結果の形式化ではありません。

import Definitions.hex_d8.hex_8d.Def_MLF_Constraints
open scoped BigOperators

namespace MindUploadLiterature.Constraints
theorem unique_solvability (e n m : ℕ) (B : Matrix (Fin e) (Fin n) ℝ)
    (w : Fin e → ℝ) (hw : ∀ k, 0 < w k) (C : Matrix (Fin m) (Fin n) ℝ) :
    (∀ rhs : (Fin n → ℝ) × (Fin m → ℝ),
      ∃! z : (Fin n → ℝ) × (Fin m → ℝ), System B w C z = rhs) ↔
    (Function.Injective (fun y : Fin m → ℝ => C.transpose.mulVec y) ∧
      ∀ x : Fin n → ℝ, B.mulVec x = 0 → C.mulVec x = 0 → x = 0) := by sorry
end MindUploadLiterature.Constraints
