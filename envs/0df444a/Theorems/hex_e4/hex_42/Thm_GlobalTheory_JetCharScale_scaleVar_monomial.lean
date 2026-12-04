-- Prove2me | Theorems.hex_e4.hex_42.Thm_GlobalTheory_JetCharScale_scaleVar_monomial
-- name    : GlobalTheory.JetCharScale.scaleVar_monomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:56:10.012841+00:00
-- url     : https://prove2.me/theorems/e4423ae2-7825-522d-9c5b-491663de39e0
-- title:
--   Jet Char Scale: scale Var monomial
-- statement:
--   The Jet Char Scale construction uses the scale Var monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetOperatorCharacterScaledTable.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetOperatorCharacterScaledTable.lean#L15-L19

import Mathlib
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_3e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorCharacterScaledTable
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.JetCharScale
variable {K : Type} [Field K]

theorem GlobalTheory.JetCharScale.scaleVar_monomial {σ : Type} (u : σ → K) (m : σ →₀ ℕ) (c : K) :
    scaleVar u (monomial m c) = (m.prod fun v e => u v ^ e) • monomial m c := by sorry
