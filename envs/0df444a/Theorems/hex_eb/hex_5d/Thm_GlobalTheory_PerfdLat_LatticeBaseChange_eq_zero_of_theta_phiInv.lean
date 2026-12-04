-- Prove2me | Theorems.hex_eb.hex_5d.Thm_GlobalTheory_PerfdLat_LatticeBaseChange_eq_zero_of_theta_phiInv
-- name    : GlobalTheory.PerfdLat.LatticeBaseChange.eq_zero_of_theta_phiInv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:16.767202+00:00
-- url     : https://prove2.me/theorems/eb5db373-867e-58d1-b908-ab2074ecfbcc
-- title:
--   Lattice Base Change: eq zero of theta phi Inv
-- statement:
--   The Lattice Base Change construction uses the eq zero of theta phi Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaPhiInv.lean#L14-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaPhiInv.lean#L14-L44

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_5b.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BaseChangeClauseInhabited_ea626e8b773844a4
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaPhiInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory WittVector GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.LatticeBaseChange
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.PerfdLat.LatticeBaseChange.eq_zero_of_theta_phiInv (S : CycPerfd p) (a : Ainf p S.R)
    (h : ∀ n, fontaineTheta S.R p ((phiInv p S.R)^[n + 1] a) = 0) : a = 0 := by sorry
