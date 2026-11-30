-- Prove2me | Theorems.hex_e3.hex_b2.Thm_GlobalTheory_Mem_Chr_IdlFact_finite_valAt_ne_one
-- name    : GlobalTheory.Mem.Chr.IdlFact.finite_valAt_ne_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:40:13.486924+00:00
-- url     : https://prove2.me/theorems/e3b20ac0-2af2-485b-852a-0e9877ea0ed5
-- title:
--   Idl Fact: finite val At ne one
-- statement:
--   The Idl Fact construction uses the finite val At ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsProdUnifMulUnitIdl.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsProdUnifMulUnitIdl.lean#L49-L52

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_87.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdUnifMulUnitIdl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.IdlFact
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.Mem.Chr.IdlFact.finite_valAt_ne_one (a : Ideles L) : {v | valAt v a ≠ 1}.Finite := by sorry
