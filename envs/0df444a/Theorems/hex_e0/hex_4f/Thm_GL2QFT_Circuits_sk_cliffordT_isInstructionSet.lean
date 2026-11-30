-- Prove2me | Theorems.hex_e0.hex_4f.Thm_GL2QFT_Circuits_sk_cliffordT_isInstructionSet
-- name    : GL2QFT.Circuits.sk_cliffordT_isInstructionSet
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T17:09:22.676443+00:00
-- url     : https://prove2.me/theorems/e04f2f81-35a3-5443-8ce3-55cf5d75a1e6
-- title:
--   Exact 6-gate Clifford+T generating set is an instruction set for SU(2)
-- statement:
--   Any finite subset $G \subset \mathrm{SU}(2)$ closed under inverses and containing the six canonical $\pm iX$, $\pm iZ$, and $\pi/8$-conjugate Clifford+$T$ elements satisfies `SKAlgorithm.Qudit.IsInstructionSet G` (dense generation of $\mathrm{SU}(2)$).
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Theorem 6.1 / Appendix (Solovay-Kitaev universality)

import Definitions.hex_68.hex_d1.Def_SKAlgorithm_Qudit_Model

open Classical
open scoped Matrix
open SKAlgorithm.Qudit

namespace GL2QFT
namespace Circuits

theorem sk_cliffordT_isInstructionSet
    (G : Finset (SU 2))
    (hinv : ∀ g ∈ G, g⁻¹ ∈ G)
    (hgen : ∀ i : Fin 6, ∃ g ∈ G, (g : Matrix (Fin 2) (Fin 2) ℂ) =
      match i with
      | 0 => !![0, Complex.I; Complex.I, 0]
      | 1 => !![0, -Complex.I; -Complex.I, 0]
      | 2 => !![Complex.I, 0; 0, -Complex.I]
      | 3 => !![-Complex.I, 0; 0, Complex.I]
      | 4 => !![((2 + Real.sqrt 2) / 4 : ℝ) - ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I,
               -(((Real.sqrt 2 - 2) / 4 : ℝ) : ℂ) + ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I;
               (((Real.sqrt 2 - 2) / 4 : ℝ) : ℂ) + ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I,
               ((2 + Real.sqrt 2) / 4 : ℝ) + ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I]
      | 5 => !![((2 + Real.sqrt 2) / 4 : ℝ) + ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I,
               -(((2 - Real.sqrt 2) / 4 : ℝ) : ℂ) - ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I;
               (((2 - Real.sqrt 2) / 4 : ℝ) : ℂ) - ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I,
               ((2 + Real.sqrt 2) / 4 : ℝ) - ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I]) :
    IsInstructionSet G := by sorry

end Circuits
end GL2QFT
