-- Prove2me | Theorems.hex_f6.hex_13.Thm_PPSLattice_FiniteCoins_membershipCircuitCode_polyTimeOn
-- name    : PPSLattice.FiniteCoins.membershipCircuitCode_polyTimeOn
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:52:01.314547+00:00
-- url     : https://prove2.me/theorems/f6138d82-de7b-5677-8fa0-63f4f1e5782f
-- title:
--   Polynomial time for the exact PPS membership circuit generator
-- statement:
--   The exact published membership circuit, with its original gate list, output wire and unary wire codes, can be generated in polynomial time from the binary population and recipient-set encoding.
-- source:
--   Construction 4.6, KGen, and Claim 4.10 in Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_61.hex_e3.Def_PPSLattice_memCircuit
import Definitions.hex_f7.hex_b2.Def_PPSLattice_encSet
import Definitions.hex_75.hex_f1.Def_PPSLattice_PolyTimeOn
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem membershipCircuitCode_polyTimeOn :
    PolyTimeOn (fun a : ℕ × Finset ℕ => BeyondDS.tup [encBin a.1,encSet a.2])
      (fun a => (memCircuit a.1 a.2).code) := by sorry

end PPSLattice.FiniteCoins
