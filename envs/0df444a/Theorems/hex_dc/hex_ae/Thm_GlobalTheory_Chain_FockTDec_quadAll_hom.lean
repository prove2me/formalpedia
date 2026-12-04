-- Prove2me | Theorems.hex_dc.hex_ae.Thm_GlobalTheory_Chain_FockTDec_quadAll_hom
-- name    : GlobalTheory.Chain.FockTDec.quadAll_hom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:19:31.632305+00:00
-- url     : https://prove2.me/theorems/dcae3854-f300-55dc-896d-9d2612571945
-- title:
--   Fock TDec: quad All hom
-- statement:
--   The Fock TDec construction uses the quad All hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockTargetGlActionEqQuadraticAddNonRaising.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockTargetGlActionEqQuadraticAddNonRaising.lean#L107-L114

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_4a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockTargetGlActionEqQuadraticAddNonRaising
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.FockTDec
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {D : D7} {a b : ℕ} (τ : D.what₂.Tau) (ε : Fin a → Bool) (ε' : Fin b → Bool)

theorem GlobalTheory.Chain.FockTDec.quadAll_hom (Y : Matrix (Fin b) (Fin b) ℂ) : (quadAll τ ε ε' Y).IsHomogeneous 2 := by sorry
