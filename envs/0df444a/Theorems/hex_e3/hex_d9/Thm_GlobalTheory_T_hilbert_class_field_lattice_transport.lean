-- Prove2me | Theorems.hex_e3.hex_d9.Thm_GlobalTheory_T_hilbert_class_field_lattice_transport
-- name    : GlobalTheory.T.hilbert_class_field_lattice_transport
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:31:21.458784+00:00
-- url     : https://prove2.me/theorems/e3d90bd4-73d3-5925-83a1-0f04ec09fd2f
-- title:
--   T: hilbert class field lattice transport
-- statement:
--   The T construction uses the hilbert class field lattice transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertClassFieldLatticeTransportStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertClassFieldLatticeTransportStatement.lean#L7-L8

import Mathlib
import Definitions.hex_51.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertClassFieldLatticeTransport
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_01.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertClassFieldLatticeTransportStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hilbert_class_field_lattice_transport : GlobalTheory.Published.HilbertClassFieldJ → LatAlg → LatConj → GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.Transport := by sorry
