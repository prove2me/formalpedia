-- Prove2me | Theorems.hex_f7.hex_d3.Thm_GroundTheory_PAdicHodge_EigenWitt_exists_unit_aInf_eigen
-- name    : GroundTheory.PAdicHodge.EigenWitt.exists_unit_aInf_eigen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:50:04.869789+00:00
-- url     : https://prove2.me/theorems/f7d3b70b-cae9-5e25-9045-2b791be10d2d
-- title:
--   Eigen Witt: exists unit a Inf eigen
-- statement:
--   The Eigen Witt construction uses the exists unit a Inf eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean#L263-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean#L263-L273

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

theorem GroundTheory.PAdicHodge.EigenWitt.exists_unit_aInf_eigen (w : ℤ_[p]ˣ) :
    ∃ b : (WittVector p (Fpbar p))ˣ,
      WittVector.frobenius (b : WittVector p (Fpbar p)) = (b : WittVector p (Fpbar p)) * padicIntToWittFpbar (w : ℤ_[p]) ∧
      ∀ σ : Gal(PadicAlgCl p/K), ∃ z : ℤ_[p],
        σ • wittToAInf (b : WittVector p (Fpbar p)) =
          IsPerfectoidField.padicIntToWitt p z * wittToAInf (b : WittVector p (Fpbar p)) := by sorry
