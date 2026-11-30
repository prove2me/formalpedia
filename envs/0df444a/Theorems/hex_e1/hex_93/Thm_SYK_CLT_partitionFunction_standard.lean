-- Prove2me | Theorems.hex_e1.hex_93.Thm_SYK_CLT_partitionFunction_standard
-- name    : SYK.CLT.partitionFunction_standard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:06:38.852338+00:00
-- url     : https://prove2.me/theorems/e1939e4f-6afb-567d-ac11-d12f616e67af
-- title:
--   CLT: partition Function standard
-- statement:
--   Specializing the existing definition gives the trace normalization in
--   `subsec:SYK-model`; this does not assert representation independence.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Normalization.lean#L19-L26
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Normalization.lean#L19-L26

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Definitions.hex_5a.hex_b4.Def_SYK_Model_StandardRepresentation
public import Definitions.hex_d7.hex_2f.Def_SYK_CLT_Normalization
set_option autoImplicit true
@[expose] public section
public section
open SYK SYK.CLT

theorem SYK.CLT.partitionFunction_standard (P : Params) (hN : Even P.N) (z : ℂ)
    (g : CouplingSpace P.N P.q) :
    partitionFunction P (standardMajoranaSystem P.N hN) z g =
      ((2 : ℂ) ^ (P.N / 2))⁻¹ *
        SYK.partitionFunction z
          (normalizedHamiltonian P (standardMajoranaSystem P.N hN) g) := by sorry
