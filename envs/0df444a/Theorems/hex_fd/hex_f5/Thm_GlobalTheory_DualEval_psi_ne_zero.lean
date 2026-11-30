-- Prove2me | Theorems.hex_fd.hex_f5.Thm_GlobalTheory_DualEval_psi_ne_zero
-- name    : GlobalTheory.DualEval.psi_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:03:11.681671+00:00
-- url     : https://prove2.me/theorems/fdf5e7a1-f8f0-4607-80c3-46f103ada17d
-- title:
--   Dual Eval: psi ne zero
-- statement:
--   The Dual Eval construction uses the psi ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalRingPointDualNumberSndLinearDerivation.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalRingPointDualNumberSndLinearDerivation.lean#L62-L63

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_1e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalRingPointDualNumberSndLinearDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TangentOrigin
noncomputable section
open GlobalTheory GlobalTheory.DualEval
attribute [local instance] RingHom.ker_isPrime
variable {S K : Type} [CommRing S] [Field K] (ψ : S →+* K)

theorem GlobalTheory.DualEval.psi_ne_zero (t : (RingHom.ker ψ).primeCompl) : ψ t ≠ 0 := by sorry
