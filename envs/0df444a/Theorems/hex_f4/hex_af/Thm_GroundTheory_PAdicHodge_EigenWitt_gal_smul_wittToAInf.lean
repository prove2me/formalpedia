-- Prove2me | Theorems.hex_f4.hex_af.Thm_GroundTheory_PAdicHodge_EigenWitt_gal_smul_wittToAInf
-- name    : GroundTheory.PAdicHodge.EigenWitt.gal_smul_wittToAInf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:20:24.75708+00:00
-- url     : https://prove2.me/theorems/f4afe020-e464-5b47-ae71-50c9662339bb
-- title:
--   Eigen Witt: gal smul witt To AInf
-- statement:
--   The Eigen Witt construction uses the gal smul witt To AInf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean#L136-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean#L136-L140

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_ff.hex_c9.Def_GroundTheory_PAdicHodge_TiltField
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "C♭" => Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p]) normInteger_integers p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.EigenWitt.gal_smul_wittToAInf (σ : Gal(PadicAlgCl p/K)) (x : WittVector p (Fpbar p)) :
    σ • wittToAInf x = wittToAInf (WittVector.map (galFpbar σ) x) := by sorry
