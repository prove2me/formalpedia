-- Prove2me | Theorems.hex_e9.hex_ce.Thm_MindUploadLiterature_Covariance_difference_skew
-- name    : MindUploadLiterature.Covariance.difference_skew
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:05:58.772719+00:00
-- url     : https://prove2.me/theorems/e9ced9b4-533c-556f-88d5-a346e21ca5c2
-- title:
--   MLF01-L1 Skew-symmetry condition for differences satisfying the same covariance
-- statement:
--   For any dimension $n$ and real matrices $A,A_0,S,Q$, suppose $S$ is symmetric and $A_0S+SA_0^{\mathsf T}+Q=0$. Then $AS+SA^{\mathsf T}+Q=0$ holds if and only if $(A-A_0)S$ is skew-symmetric. Invertibility or positive definiteness of $S$ and symmetry of $Q$ are not assumed in this lemma.
-- source:
--   追加定式化 MLF01。動機：An & Kang (2026), What we fit determines what we can explain, §4・§6, https://doi.org/10.3389/fnins.2026.2003835 。以下の有限行列の命題はこのミッションで追加した演習仕様であり、論文中の定理の転載ではありません。

import Definitions.hex_d9.hex_78.Def_MLF_Covariance
open scoped BigOperators

namespace MindUploadLiterature.Covariance
theorem difference_skew (n : ℕ) (A A₀ S Q : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.transpose = S) (h₀ : Balance A₀ S Q) :
    Balance A S Q ↔ (((A - A₀) * S).transpose = -((A - A₀) * S)) := by sorry
end MindUploadLiterature.Covariance
