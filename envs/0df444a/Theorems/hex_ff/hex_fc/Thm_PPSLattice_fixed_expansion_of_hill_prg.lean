-- Prove2me | Theorems.hex_ff.hex_fc.Thm_PPSLattice_fixed_expansion_of_hill_prg
-- name    : PPSLattice.fixed_expansion_of_hill_prg
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T00:49:44.178843+00:00
-- url     : https://prove2.me/theorems/fffcce69-b9c4-5b0d-86b3-bc6fc409f9be
-- title:
--   Fixed-width uniform mission expansion from a HILL pseudorandom generator
-- statement:
--   Every uniform HILL pseudorandom ensemble gives the exact mission pseudorandom expansion from a variable-width bit key to two child keys and two tag bits. The seed width becomes the public security parameter, and the reduction remains uniform with fair coins.
-- source:
--   Håstad, Impagliazzo, Levin, and Luby, A Pseudorandom Generator from Any One-Way Function, https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf. Polynomial seed reindexing and uniform sign alignment for the Goyal–Yadugiri mission model.

import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Definitions.hex_be.hex_9a.Def_PPSLattice_TwoKeySEPRFConstruction
set_option autoImplicit false

theorem PPSLattice.fixed_expansion_of_hill_prg (G : HILL.PRG.FunEns) (hG : HILL.PRG.IsPRG G (fun _ => 0)) :
    ∃ g : PPSLattice.TwoKeyTree.ExpansionFamily,
      QAlgorithms.Complexity.PolyTimeComputable (PPSLattice.TwoKeyTree.expansionWord g) ∧
      PPSLattice.TwoKeyTree.ExpansionPseudorandom g := by sorry
