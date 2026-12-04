-- Prove2me | Theorems.hex_dc.hex_f3.Thm_GlobalTheory_HeightCounting_FitTw_etaT_link
-- name    : GlobalTheory.HeightCounting.FitTw.etaT_link
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:45:27.20645+00:00
-- url     : https://prove2.me/theorems/dcf30d99-3d18-5fff-8201-294fecb30229
-- title:
--   Fit Tw: eta T link
-- statement:
--   The Fit Tw construction uses the eta T link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValSqNonsplit.lean#L182-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValSqNonsplit.lean#L182-L186

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_e2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedHeckeCharIdeleValueUniformiser
import Definitions.hex_18.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSqNonsplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FitTw
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain Neutral.B1

theorem GlobalTheory.HeightCounting.FitTw.etaT_link {D : D7} {cf : CharFrame D} {C : NChoice D} {tp : TupTied D cf C} (T : NCharTied D cf C tp)
    (η : NC.HC D.host.E) (h : ∀ x, η.χ x = cf.eta.1 x) (w : PlE D.host) (α : ℂ) (ha : η.At w α) :
    D.naut.frobEig (D.naut.locG D.naut.etaT w) = {α⁻¹} := by sorry
