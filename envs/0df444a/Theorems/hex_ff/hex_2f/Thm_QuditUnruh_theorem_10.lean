-- Prove2me | Theorems.hex_ff.hex_2f.Thm_QuditUnruh_theorem_10
-- name    : QuditUnruh.theorem_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:34.354715+00:00
-- url     : https://prove2.me/theorems/ff2f00a8-99fc-5a9a-9ad1-e714a93deb41
-- title:
--   Theorem 10 — the qudit Unruh channel is a Hadamard channel
-- statement:
--   For every $d\ge2$ and $z\in[0,1)$, the qudit Unruh channel $\mathcal N_{d,z}$ is a Hadamard channel: its complementary channel $\mathcal N^C_{d,z}(\rho)=\mathrm{Tr}_B(V_z\rho V_z^\dagger)$ (6), whose environment is Eve's infinite-dimensional $d$-mode Fock space, is entanglement breaking. For every finite reference $R$ and state $\rho_{RA'}$, $(\mathrm{id}_R\otimes\mathcal N^C_{d,z})(\rho_{RA'})$ is a countable convex combination of product states.
--
--   Differences from the source:
--   - encoding: the qudit Unruh channel of Definition 1 (two-mode squeezers (2) with acceleration r), acting on single-excitation inputs → the channel of the explicit isometry (3) (unruhV d z) from ℂ^d into the tensor product of Bob's and Eve's d-mode Fock spaces, basis Fin d → ℕ, with z = tanh² r ∈ [0,1); reason: Eq. (3) is the paper's own formula for the squeezers on single-excitation inputs (quoted from [3]); 1/cosh^{d+1} r = (1−z)^{(d+1)/2} and tanh^{k−1} r = z^{(k−1)/2}; r ≥ 0 ↔ z ∈ [0,1); same channel
--   - encoding: entanglement breaking: (N^C ⊗ id)(|ψ⟩⟨ψ|) separable for the maximally entangled |ψ⟩, Eq. (25) → IsHadamard: for every finite reference ℂ^r and every density matrix ρ_{RA}, (id_R ⊗ N^C)(ρ_{RA}) is a countable convex combination of product density matrices; reason: entanglement breaking on the maximally entangled input is equivalent to entanglement breaking on all inputs (standard, [23, 24]); a countable alphabet X is what (25) allows
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Theorem 10, p. 9

import Mathlib
import Definitions.hex_44.hex_01.Def_QuditUnruh_Entropy
import Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel
import Definitions.hex_cc.hex_fa.Def_QuditUnruh_UnruhCloner

/-!
Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Theorem 10, p. 9:
"The qudit Unruh channel is a Hadamard channel."

Definition 3 (p. 6): "A noisy quantum channel `N^{A'→B}` is a Hadamard channel if its
complementary channel `(N^C)^{A'→E}` is entanglement breaking."

Formalization: the complement `N^C_{d,z}(ρ) = Tr_B(V_z ρ V_z†)` of the isometry (3) has an
infinite-dimensional environment (Eve's `d`-mode Fock space, basis `Fin d → ℕ`); separability on
`R ⊗ E` is a countable convex combination of product density matrices.
-/

namespace QuditUnruh

/-- **Theorem 10.** For `d ≥ 2` and `z ∈ [0, 1)`, the qudit Unruh channel is a Hadamard channel:
its complementary channel (6) is entanglement breaking. -/
theorem theorem_10 (d : ℕ) (hd : 2 ≤ d) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    IsHadamard (unruhV d z) := by sorry

end QuditUnruh
