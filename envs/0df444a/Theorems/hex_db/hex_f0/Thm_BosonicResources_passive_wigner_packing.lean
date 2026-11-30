-- Prove2me | Theorems.hex_db.hex_f0.Thm_BosonicResources_passive_wigner_packing
-- name    : BosonicResources.passive_wigner_packing
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T17:46:40.195443+00:00
-- url     : https://prove2.me/theorems/dbf0c709-b767-4a78-b1e5-6f3cd19a00e9
-- title:
--   A passive Gaussian packing with small one-sample Wigner relative entropy
-- statement:
--   There are universal constants $A,B>0$ such that for all sufficiently large $n$ and all $0<\varepsilon\le1/36$, there is a family of $M\ge8$ centered passive Gaussian states with $\log M\ge A n^2$. Each covariance is bounded above by the identity. Distinct states have trace distance strictly greater than $2\varepsilon$, while all ordered pairs of their Wigner laws satisfy $\mathrm{KL}(\mathcal N(0,\Sigma_i)\Vert\mathcal N(0,\Sigma_j))\le B\varepsilon^2/n$. In Eq. (S52) take perturbation $180\varepsilon\le5$. Eq. (S56) gives separation at least $180\varepsilon/54$. The finite family and its one-sample estimates are independent of the measurement and the number of copies.
-- source:
--   Chen et al., What resources are needed for optimal learning of bosonic Gaussian states?, Appendix C.1, proof of Theorem S3, Lemma C.1 and Eqs. (S52), (S53), (S56), (S60). https://arxiv.org/html/2603.18136v2#A3.SS1

import Mathlib
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_4a.hex_f7.Def_BosonicLearn_IsPassive
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix

namespace BosonicResources

/-- The passive, near-vacuum finite ensemble used in the proof of Theorem S3
of arXiv:2603.18136, Appendix C.1, Eqs. (S52)–(S60). With a universal
covariance bound, it has exponentially many states, pairwise trace distance
greater than twice the target error, and pairwise one-sample Wigner KL
divergence of order ε²/n. The paper takes the perturbation parameter to be
180ε, and Eq. (S56) gives separation at least (180/54)ε. -/
theorem passive_wigner_packing :
    ∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 < B ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 36 →
        ∃ M : ℕ, 8 ≤ M ∧ A * (n : ℝ) ^ 2 ≤ Real.log M ∧
          ∃ (ρ : Fin M → State (Occupation (Fin n)))
            (S : Fin M → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
            (∀ a, IsPassive (ρ a) ∧ IsGaussianState (ρ a) 0 (S a) ∧
              ((1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S a).PosSemidef) ∧
            (∀ a b, a ≠ b → ENNReal.ofReal ε + ENNReal.ofReal ε <
              traceDist (ρ a).coefficients (ρ b).coefficients) ∧
            ∀ a b, klDiv (multivariateGaussian 0 (S a)) (multivariateGaussian 0 (S b)) ≤
              ENNReal.ofReal (B * ε ^ 2 / n) := by sorry

end BosonicResources
