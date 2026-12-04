-- Prove2me | Theorems.hex_ff.hex_68.Thm_GlobalTheory_CompanionTheory_LatOKElem_div_mem_sub
-- name    : GlobalTheory.CompanionTheory.LatOKElem.div_mem_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:21:55.076612+00:00
-- url     : https://prove2.me/theorems/ff68f5db-7e68-5e3b-aef6-6da49ad83f13
-- title:
--   Lat OKElem: div mem sub
-- statement:
--   The Lat OKElem construction uses the div mem sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L73-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L73-L86

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatOKElem
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W)

theorem GlobalTheory.CompanionTheory.LatOKElem.div_mem_sub (l M c : ℕ) (hl : l ≠ 0) (hM : 2 * c ≤ M) :
    ((l : ℚ) ^ (2 * c))⁻¹ • f ξ ∈ sub f ξ l M := by sorry
