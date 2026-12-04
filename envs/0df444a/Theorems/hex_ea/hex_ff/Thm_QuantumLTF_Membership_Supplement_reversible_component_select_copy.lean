-- Prove2me | Theorems.hex_ea.hex_ff.Thm_QuantumLTF_Membership_Supplement_reversible_component_select_copy
-- name    : QuantumLTF.Membership.Supplement.reversible_component_select_copy
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T22:35:56.069819+00:00
-- url     : https://prove2.me/theorems/eaff8eea-9e68-5903-abe2-a5171564b99b
-- title:
--   A reversible conditional copy of the selected tomography component
-- statement:
--   Given a selection bit and two same-width source strings, a reversible Boolean circuit XORs the selected source into the destination using at most three gates per output bit. All source and other non-destination wires are preserved. With a zero destination this copies whichever source is chosen by the norm-comparison bit.
-- source:
--   Supporting reversible arithmetic for the real-component selection in Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.6.

import Mathlib
import Definitions.hex_26.hex_4c.Def_Section5Verified_Section5ReversibleBooleanCompiler
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
open QAlgorithms QuantumLTF.Membership Thm49Primitives
set_option autoImplicit false

theorem QuantumLTF.Membership.Supplement.reversible_component_select_copy
    {m a : ℕ} (f : Fin m) (x y : Fin a → Fin m) (out : Fin a ↪ Fin m)
    (hf : ∀ i, f ≠ out i) (hx : ∀ i j, x i ≠ out j) (hy : ∀ i j, y i ≠ out j) :
    ∃ C : Circuit gatesRev m, C.size ≤ 3*a ∧
      ∀ z : Qubits m, ∃ z' : Qubits m, act C.unitary (ket z) = ket z' ∧
        (∀ j, j ∉ Set.range out → z' j = z j) ∧
        ∀ i, z' (out i) = xor (z (out i)) (if z f then z (y i) else z (x i)) := by sorry
