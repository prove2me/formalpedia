-- Prove2me | Theorems.hex_e6.hex_18.Thm_QuantumOnePCA369_PauliPCA_pauli_translation_form
-- name    : QuantumOnePCA369.PauliPCA.pauli_translation_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:19:05.297422+00:00
-- url     : https://prove2.me/theorems/e618080e-7050-59d9-b768-de72f5c6177b
-- title:
--   $\langle u|\sigma_{x,0}|v\rangle=\sum_y\langle u|y+x\rangle\langle y|v\rangle$ (translation Paulis as convolution)
-- statement:
--   Let $u,v\in\mathbb C^{2^n}$, indexed by $\mathbb F_2^n$, and let $x\in\mathbb F_2^n$. The Pauli matrix $\sigma_{x,0}=X^{x_1}\otimes\dots\otimes X^{x_n}$ acts as the translation $|y\rangle\mapsto|y+x\rangle$, and
--
--   $$\langle u|\sigma_{x,0}|v\rangle=\sum_{y\in\mathbb F_2^n}\langle u|y+x\rangle\langle y|v\rangle=\sum_{y}\overline{u(y+x)}\,v(y).$$
--
--   Along the horizontal $H=\{(x,0)\}$, the forms $\langle u|\sigma_{x,0}|v\rangle$ are therefore the values of a convolution of $\bar u$ and $v$ over $\mathbb F_2^n$. All $2^n$ of them can be computed at once with the fast Walsh–Hadamard transform. The completing-the-square identity of Lemma 3.3 reduces general affine Pauli families to this case.
--
--   **Formalization Note** $\langle u|M|v\rangle$ is `star u ⬝ᵥ (M *ᵥ v)`, and $\sigma_{x,0}$ is `pauli x 0` from `Def_QuantumOnePCA369_PauliPCA_Basic`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), §1.1.1 Affine Pauli Sampling (p. 4): "Along the centered horizontal $H=\{(x,0):x\in\mathbb F_2^n\}$, for instance, one notices that the Paulis consist of translations on the computational basis. The forms of interest are therefore just evaluations of a certain convolution between $|u\rangle$ and $|v\rangle$: $\langle u|\sigma_{x,0}|v\rangle=\sum_y\langle u|y+x\rangle\langle y|v\rangle$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem pauli_translation_form :
    ∀ {n : ℕ} (u v : Bits n → ℂ) (x : Bits n), star u ⬝ᵥ (pauli x 0 *ᵥ v) = ∑ y : Bits n, star (u (y + x)) * v y := by sorry

end QuantumOnePCA369.PauliPCA
