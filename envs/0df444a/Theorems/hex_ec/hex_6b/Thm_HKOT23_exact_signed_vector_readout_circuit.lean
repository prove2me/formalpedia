-- Prove2me | Theorems.hex_ec.hex_6b.Thm_HKOT23_exact_signed_vector_readout_circuit
-- name    : HKOT23.exact_signed_vector_readout_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T23:47:14.909578+00:00
-- url     : https://prove2.me/theorems/ec6b8a02-4456-5d95-bd99-6fba60395b3e
-- title:
--   Exact reversible fixed-point readout of an integer power column
-- statement:
--   Given a vector of signed two’s-complement registers, a reversible Boolean circuit writes the same integers to disjoint offset-binary output registers. The public fixed-point readout is the exact signed integer divided by the common dyadic scale. The circuit uses at most two gates per output bit. One vector can contain both the real and imaginary coordinates of the chosen integer power column.
-- source:
--   Haah, Kothari, O’Donnell and Tang, arXiv:2302.14066v2 Appendix C, finite-precision postprocessing for pure-state tomography. Coordinatewise reusable readout from the verified Section 5 dyadic output circuit.

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_f2.hex_cd.Def_Section5Verified_Section5TwosComplement
import Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev

set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives

theorem HKOT23.exact_signed_vector_readout_circuit
    {N W a f : ℕ} (src dst : Fin N → Fin (a+1) ↪ Fin W)
    (hpair : ∀ i j, i ≠ j → ∀ e k, dst i e ≠ dst j k)
    (hdisj : ∀ i j e k, src i e ≠ dst j k) :
    ∃ c : Circuit gatesRev W, c.size ≤ 2*(a+1)*N ∧
      ∀ z : Qubits W, (∀ i e, z (dst i e)=false) →
        (∀ i, -(2:ℤ)^a ≤ section5_integer_bit_value (section5_twos_coefficient (a+1)) (z ∘ src i)) →
        (∀ i, section5_integer_bit_value (section5_twos_coefficient (a+1)) (z ∘ src i) < (2:ℤ)^a) →
        ∃ z' : Qubits W, act c.unitary (ket z)=ket z' ∧
          (∀ j, (∀ i, j ∉ Set.range (dst i)) → z' j=z j) ∧
          ∀ i, readFp (⟨fun e => dst i e.rev, fun _ _ h => Fin.rev_injective ((dst i).injective h)⟩) f z' =
            (section5_integer_bit_value (section5_twos_coefficient (a+1)) (z ∘ src i):ℝ)/(2:ℝ)^f := by sorry
