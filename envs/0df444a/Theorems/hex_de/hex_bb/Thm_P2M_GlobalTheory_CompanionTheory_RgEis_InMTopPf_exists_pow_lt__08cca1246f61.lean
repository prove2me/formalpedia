-- Prove2me | Theorems.hex_de.hex_bb.Thm_P2M_GlobalTheory_CompanionTheory_RgEis_InMTopPf_exists_pow_lt__08cca1246f61
-- name    : P2M_GlobalTheory_CompanionTheory_RgEis_InMTopPf_exists_pow_lt__08cca1246f61
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:31:06.733256+00:00
-- url     : https://prove2.me/theorems/debb2edb-70f5-5ed6-97f0-821ab6e657fc
-- title:
--   P2 M Global Theory Companion Theory Rg Eis In MTop Pf exists pow lt  08cca1246f61: P2 M Global Theory Companion Theory Rg Eis In MTop Pf exists pow lt  08cca1246f61
-- statement:
--   The P2 M Global Theory Companion Theory Rg Eis In MTop Pf exists pow lt  08cca1246f61 construction uses the P2 M Global Theory Companion Theory Rg Eis In MTop Pf exists pow lt  08cca1246f61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfForallInM.lean#L41-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfForallInM.lean#L41-L63

import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_35.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfForallInM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEis GlobalTheory.CompanionTheory.RgEis.InMTopPf
variable {k : Type} [Field k] [NumberField k]

theorem P2M_GlobalTheory_CompanionTheory_RgEis_InMTopPf_exists_pow_lt__08cca1246f61 {c a : WithZero (Multiplicative ℤ)} (ha : a ≠ 0) (hc : c < 1) : ∃ n : ℕ, c ^ n < a := by sorry

alias «GlobalTheory».«CompanionTheory».«RgEis».«InMTopPf».«exists_pow_lt'» := P2M_GlobalTheory_CompanionTheory_RgEis_InMTopPf_exists_pow_lt__08cca1246f61
