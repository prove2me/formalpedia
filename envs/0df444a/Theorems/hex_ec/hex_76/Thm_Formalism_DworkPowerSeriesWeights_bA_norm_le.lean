-- Prove2me | Theorems.hex_ec.hex_76.Thm_Formalism_DworkPowerSeriesWeights_bA_norm_le
-- name    : Formalism.DworkPowerSeriesWeights.bA_norm_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T21:53:14.610227+00:00
-- url     : https://prove2.me/theorems/ec760054-b9e8-4bc2-8d64-5d1cc880ccdf
-- title:
--   Dwork Power Series Weights: b A norm le
-- statement:
--   The Dwork Power Series Weights construction uses the b A norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/FirstRowMinorDegreeLeOne.lean#L438-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/FirstRowMinorDegreeLeOne.lean#L438-L444

import Definitions.hex_f1.hex_f8.Def_Formalism_GaussJetBounds_StatementN
import Definitions.hex_96.hex_ea.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffAevalLinP
import Definitions.hex_34.hex_ae.Def_Formalism_GaussJetBounds_GaussJetProofs_ThmAOp
import Definitions.hex_dd.hex_e6.Def_Formalism_GaussJetBounds_MonoShapeTop
import Definitions.hex_1d.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_NormDetLeOneOfEntries
import Definitions.hex_33.hex_4a.Def_Formalism_GaussJetBounds_GaussJetProofs_MfactEqProdUniv
import Definitions.hex_79.hex_be.Def_Formalism_GaussJetBounds_GaussJetProofs_FirstRowMinorDegreeLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u
open Formalism Formalism.DworkPowerSeriesWeights
open MvPolynomial
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {H : Type} {N0 : ℕ}

theorem Formalism.DworkPowerSeriesWeights.bA_norm_le [DecidableEq H] {N1 : ℕ} (x : Bool × H → Matrix (Fin N0) (Fin N0) K)
    (hx : ∀ τ i a, ‖x τ i a‖ ≤ 1) (hdet : ∀ τ, ‖(x τ).det‖ = 1)
    (y : Bool × H × Fin N0 × Fin N1) (z : (Bool × H) × Fin N0 × Fin N1) : ‖bA x y z‖ ≤ 1 := by sorry
