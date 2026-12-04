-- Prove2me | Theorems.hex_f0.hex_ec.Thm_GlobalTheory_Mem_Col2_CurveLat_mem_lamOf_top
-- name    : GlobalTheory.Mem.Col2.CurveLat.mem_lamOf_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:20:14.799486+00:00
-- url     : https://prove2.me/theorems/f0ec33e4-e41b-5218-bade-cf5a0e976b5d
-- title:
--   Curve Lat: mem lam Of top
-- statement:
--   The Curve Lat construction uses the mem lam Of top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCurveLattice.lean#L79-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCurveLattice.lean#L79-L95

import Mathlib
import Definitions.hex_79.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralHalf
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCurveLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.CurveLat
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.Mem.Col2.CurveLat.mem_lamOf_top (δ z : ℂ) : z ∈ Th.lamOf H ⊤ δ ↔ ∃ c : 𝓞 H.K, z = δ * embO H c := by sorry
