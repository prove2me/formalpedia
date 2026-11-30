-- Prove2me | Theorems.hex_fc.hex_7b.Thm_PositivityTheory_Rg_Sw_LC_B1_opMono_shiftL
-- name    : PositivityTheory.Rg.Sw.LC.B1.opMono_shiftL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:59:09.664161+00:00
-- url     : https://prove2.me/theorems/fc7befae-3a5d-474b-8895-94f03c86df4c
-- title:
--   B1: op Mono shift L
-- statement:
--   The B1 construction uses the op Mono shift L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/PolynomialDerivatives/PderivPowMonomial.lean#L132-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/PolynomialDerivatives/PderivPowMonomial.lean#L132-L137

import Definitions.hex_0f.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_CoreSt
import Definitions.hex_14.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_PderivPowMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC PositivityTheory.Rg.Sw.LC.B1
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LC
variable {m n : ℕ}
local notation "σ" => Fin m × Fin n × Bool

theorem PositivityTheory.Rg.Sw.LC.B1.opMono_shiftL (t : σ ⊕ σ →₀ ℕ) (μ : σ →₀ ℕ) (f : PX m n) :
    opMono (t + Finsupp.mapDomain Sum.inl μ) f = monomial μ 1 * opMono t f := by sorry
