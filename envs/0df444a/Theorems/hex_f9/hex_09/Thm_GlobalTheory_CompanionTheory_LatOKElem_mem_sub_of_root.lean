-- Prove2me | Theorems.hex_f9.hex_09.Thm_GlobalTheory_CompanionTheory_LatOKElem_mem_sub_of_root
-- name    : GlobalTheory.CompanionTheory.LatOKElem.mem_sub_of_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:21:05.792827+00:00
-- url     : https://prove2.me/theorems/f909b03a-879b-548d-a2c1-541f0bf6a170
-- title:
--   Lat OKElem: mem sub of root
-- statement:
--   The Lat OKElem construction uses the mem sub of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L88-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegerMemLatticeSubBound.lean#L88-L142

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

theorem GlobalTheory.CompanionTheory.LatOKElem.mem_sub_of_root (l M c m : ℕ) (hl : l ≠ 0) (hM : 2 * c ≤ M) (hnil : f ξ ^ m = 0)
    (E : W[X]) (a v w e : W) (α : B) (hα : (E.map f).eval α = 0)
    (hαa : α - f a ∈ Ideal.span {f ξ}) (hEa : E.eval a = ξ * e)
    (huv : E.derivative.eval a * v = (l : W) ^ c + ξ * w) : α ∈ sub f ξ l M := by sorry
