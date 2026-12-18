-- Prove2me | Theorems.hex_fb.hex_b4.Thm_RedundancyFreeHam_lemma_8
-- name    : RedundancyFreeHam.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:21.080674+00:00
-- url     : https://prove2.me/theorems/fbb4805d-a600-528d-8514-1bec15fc247a
-- title:
--   Lemma 8: the three-qubit block — ground space = code, $hP=-RP$, $M^{X,Z}_\mu\succ0$, and the encoded XY identity
-- statement:
--   For every choice of the states $|a\pm\rangle,|b\pm\rangle,|c\pm\rangle$ as in Eqs. (85)-(88):
--
--   1. the block Hamiltonian $h$ has ground energy $-R$, and its ground space is two-dimensional and equal to the code $\operatorname{im}P$;
--   2. $hP=-RP$ and $h+RI\succeq(R-r)(I-P)\succeq I-P$ (Eq. (91));
--   3. every $M^X_\mu$ and $M^Z_\mu$ is positive definite, with eigenvalues $\dfrac1{\sqrt6}\pm\dfrac\chi{\sqrt3}$ (Eq. (92));
--   4. for two blocks,
--
--   $$\sum_{\mu=x,y,z}M^X_\mu\otimes M^Z_\mu=\frac12I-\frac{\chi^2}2\bigl(\bar X\otimes\bar X+\bar Y\otimes\bar Y\bigr)\qquad(93).$$
--
--   Negative physical couplings therefore produce an antiferromagnetic XY interaction between encoded qubits, which is how the QMA-hard XY model is embedded in Theorem 4.
--
--   Differences from the source:
--   - reading: the basis choices of (85)-(89), the same in every block, with ⟨c+|c−⟩ > 0 → every family of unit eigenvectors with the stated eigenvalues and ⟨c+|c−⟩ > 0, one family for both blocks; reason: the paper fixes no phases beyond these conditions; (93) is computed for the same choice in both blocks
--   - encoding: positive definite with eigenvalues 1/√6 ± χ/√3; two-dimensional ground space equal to the code → PosDef and characteristic polynomial (X − λ₊)(X − λ₋); eigenspace of −R equal to im P, of dimension 2, and no eigenvalue below −R; reason: same content
-- source:
--   arXiv:2610.03697v1, Lemma 8, p. 27 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Lemma 8, Eqs. (91)-(93), p. 27)

import Mathlib
import Definitions.hex_76.hex_51.Def_RedundancyFreeHam_Gadget

open Matrix
open scoped Kronecker ComplexOrder

namespace RedundancyFreeHam

/-- **Lemma 8** (arXiv:2610.03697v1, p. 27). For the basis choices of Eqs. (85)–(89):
1. the block Hamiltonian `h` has ground energy `−R` with a two-dimensional ground space equal to
   the code (`im P`);
2. `hP = −RP` and `h + RI ⪰ (R − r)(I − P) ⪰ I − P` (Eq. (91));
3. every `M^X_µ` and `M^Z_µ` is positive definite with eigenvalues `1/√6 ± χ/√3` (Eq. (92));
4. `Σ_{µ=x,y,z} M^X_µ ⊗ M^Z_µ = ½ I − (χ²/2)(X̄ ⊗ X̄ + Ȳ ⊗ Ȳ)` (Eq. (93)). -/
theorem lemma_8 (B : GadgetBasis) (hB : B.Valid) :
    (Module.End.eigenspace (Matrix.toLin' gadgetH) (-(gadgetR : ℂ)) =
        LinearMap.range (Matrix.toLin' B.codeProj) ∧
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' B.codeProj)) = 2 ∧
      ∀ μ ∈ spectrum ℂ gadgetH, -gadgetR ≤ μ.re) ∧
    gadgetH * B.codeProj = (-(gadgetR : ℂ)) • B.codeProj ∧
    (gadgetH + (gadgetR : ℂ) • 1 - ((gadgetR - gadgetr : ℝ) : ℂ) • (1 - B.codeProj)).PosSemidef ∧
    (((gadgetR - gadgetr : ℝ) : ℂ) • (1 - B.codeProj) - (1 - B.codeProj)).PosSemidef ∧
    (∀ mu : Fin 3,
      (B.MX mu).PosDef ∧ (B.MZ mu).PosDef ∧
      (B.MX mu).charpoly =
        (Polynomial.X - Polynomial.C ((1 / Real.sqrt 6 + gadgetChi / Real.sqrt 3 : ℝ) : ℂ)) *
          (Polynomial.X - Polynomial.C ((1 / Real.sqrt 6 - gadgetChi / Real.sqrt 3 : ℝ) : ℂ)) ∧
      (B.MZ mu).charpoly =
        (Polynomial.X - Polynomial.C ((1 / Real.sqrt 6 + gadgetChi / Real.sqrt 3 : ℝ) : ℂ)) *
          (Polynomial.X - Polynomial.C ((1 / Real.sqrt 6 - gadgetChi / Real.sqrt 3 : ℝ) : ℂ))) ∧
    ∑ mu : Fin 3, B.MX mu ⊗ₖ B.MZ mu =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        ((gadgetChi ^ 2 / 2 : ℝ) : ℂ) • (pauli1 1 ⊗ₖ pauli1 1 + pauli1 2 ⊗ₖ pauli1 2) := by sorry

end RedundancyFreeHam
