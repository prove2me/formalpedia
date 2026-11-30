-- Prove2me | Theorems.hex_fe.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_genU_indep
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.genU_indep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:02:52.612824+00:00
-- url     : https://prove2.me/theorems/fe4174d5-10e3-4f13-856d-e8aebb26733b
-- title:
--   Cell: gen U indep
-- statement:
--   The Cell construction uses the gen U indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitOfSumEqOne.lean#L227-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitOfSumEqOne.lean#L227-L232

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_73.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetMulExpand
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.genU_indep (Ω : Type) [Field Ω] {S : Type} (r : S → ℕ) :
    AlgebraicIndependent Ω (fun q : GenIx r =>
      algebraMap (MvPolynomial (GenIx r) Ω) (GenField Ω r) (MvPolynomial.X q)) := by sorry
