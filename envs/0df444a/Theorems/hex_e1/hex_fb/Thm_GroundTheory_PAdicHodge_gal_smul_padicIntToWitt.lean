-- Prove2me | Theorems.hex_e1.hex_fb.Thm_GroundTheory_PAdicHodge_gal_smul_padicIntToWitt
-- name    : GroundTheory.PAdicHodge.gal_smul_padicIntToWitt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:50:20.001303+00:00
-- url     : https://prove2.me/theorems/e1fbd684-3ddf-59de-874c-140ced9e258c
-- title:
--   PAdic Hodge: gal smul padic Int To Witt
-- statement:
--   The PAdic Hodge construction uses the gal smul padic Int To Witt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean#L139-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean#L139-L147

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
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
open IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.gal_smul_padicIntToWitt (σ : Gal(PadicAlgCl p/K)) (x : ℤ_[p]) :
    σ • IsPerfectoidField.padicIntToWitt (K := ℂ_[p]) p x =
      IsPerfectoidField.padicIntToWitt (K := ℂ_[p]) p x := by sorry
