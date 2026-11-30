-- Prove2me | Theorems.hex_df.hex_0a.Thm_GL2QFT_Circuits_sk_u2_approx_decomp
-- name    : GL2QFT.Circuits.sk_u2_approx_decomp
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T17:17:01.006571+00:00
-- url     : https://prove2.me/theorems/df0a1ed6-a4e6-5547-b194-0519496b4577
-- title:
--   Polynomial-time dyadic U(2) to phase-and-SU(2) quaternion decomposition
-- statement:
--   Existence of a polynomial-time computable rational quaternion decomposition $U \approx w \cdot U_0$ of any $U \in \mathrm{U}(2)$ given an $O(2^{-(4k+102)})$ dyadic approximation, producing unit rational quaternions with $O(k)$ bitlength whose product matches $U$ to entrywise error $< 2^{-(k+12)}$.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Solovay-Kitaev Theorem 6.1

import Definitions.hex_37.hex_1b.Def_GL2QFT_Circuits_Combinators
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

open Classical
open scoped Matrix
open GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity OAI.MetricKMedian.Binary

namespace GL2QFT
namespace Circuits

theorem sk_u2_approx_decomp :
    let qnorm : (((ℤ × ℤ) × (ℤ × ℤ)) × ℕ) → ℝ := fun q =>
      ((q.1.1.1 : ℝ) / q.2) ^ 2 + ((q.1.1.2 : ℝ) / q.2) ^ 2 +
      ((q.1.2.1 : ℝ) / q.2) ^ 2 + ((q.1.2.2 : ℝ) / q.2) ^ 2
    let qmat : (((ℤ × ℤ) × (ℤ × ℤ)) × ℕ) → Matrix (Fin 2) (Fin 2) ℂ := fun q =>
      !![(((q.1.1.1 : ℝ) / q.2 : ℝ) : ℂ) - (((q.1.2.2 : ℝ) / q.2 : ℝ) : ℂ) * Complex.I,
         -(((q.1.2.1 : ℝ) / q.2 : ℝ) : ℂ) - (((q.1.1.2 : ℝ) / q.2 : ℝ) : ℂ) * Complex.I;
         (((q.1.2.1 : ℝ) / q.2 : ℝ) : ℂ) - (((q.1.1.2 : ℝ) / q.2 : ℝ) : ℂ) * Complex.I,
         (((q.1.1.1 : ℝ) / q.2 : ℝ) : ℂ) + (((q.1.2.2 : ℝ) / q.2 : ℝ) : ℂ) * Complex.I]
    ∃ f : ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ)) →
        (((ℤ × ℤ) × (ℤ × ℤ)) × ℕ) × (((ℤ × ℤ) × (ℤ × ℤ)) × ℕ),
      OAI.MetricKMedian.Binary.Automatic.Poly f ∧
      (∀ ap, (f ap).1.1.1.2 = 0 ∧ (f ap).1.1.2.1 = 0) ∧
      (∀ (U : Matrix (Qubits 1) (Qubits 1) ℂ),
        U ∈ Matrix.unitaryGroup (Qubits 1) ℂ →
        ∀ (k : ℕ) (a : Qubits 1 → Qubits 1 → ℤ × ℤ),
          (∀ i j, ‖U i j - dyadicC (4 * k + 102) (a i j)‖ ≤ (1 / 2 : ℝ) ^ (4 * k + 102)) →
          let B : ℕ := 4 * k + 102
          let ap := ((a (fun _ => false) (fun _ => false), a (fun _ => false) (fun _ => true)),
                     (a (fun _ => true) (fun _ => false), a (fun _ => true) (fun _ => true)))
          let qp := f ap
          0 < qp.1.2 ∧ 0 < qp.2.2 ∧
          qnorm qp.1 = 1 ∧ qnorm qp.2 = 1 ∧
          (qp.1.1.1.1.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.1.1.1.2.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.1.1.2.1.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.1.1.2.2.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.1.2.bits.length ≤ 10 * B + 41) ∧
          (qp.2.1.1.1.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.2.1.1.2.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.2.1.2.1.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.2.1.2.2.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.2.2.bits.length ≤ 10 * B + 41) ∧
          ∀ i j : Fin 2,
            ‖((((qmat qp.1) 0 0) • qmat qp.2 : Matrix (Fin 2) (Fin 2) ℂ) -
              (U.submatrix (fun (r : Fin 2) (_ : Fin 1) => r == 1) (fun (c : Fin 2) (_ : Fin 1) => c == 1))) i j‖ <
              (1 / 2 : ℝ) ^ (k + 12)) := by sorry

end Circuits
end GL2QFT
