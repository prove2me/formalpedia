-- Prove2me | Theorems.hex_f8.hex_db.Thm_GlobalTheory_CompanionTheory_Untilt_isAdicComplete_quotient
-- name    : GlobalTheory.CompanionTheory.Untilt.isAdicComplete_quotient
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:55:42.805647+00:00
-- url     : https://prove2.me/theorems/f8db0920-3315-5d76-961a-24189d4e95cb
-- title:
--   Untilt: is Adic Complete quotient
-- statement:
--   The Untilt construction uses the is Adic Complete quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UntiltAdicComplete.lean#L27-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UntiltAdicComplete.lean#L27-L72

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_9f.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UntiltAdicComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Untilt

theorem GlobalTheory.CompanionTheory.Untilt.isAdicComplete_quotient {R : Type*} [CommRing R] (p ξ : R)
    [IsAdicComplete (Ideal.span {p}) R] (h : ∀ (n : ℕ) (x : R), p ^ n ∣ ξ * x → p ^ n ∣ x) :
    IsAdicComplete (Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) p}) (R ⧸ Ideal.span {ξ}) := by sorry
