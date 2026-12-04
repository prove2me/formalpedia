-- Prove2me | Theorems.hex_e6.hex_24.Thm_UpperTheory_V_InvT_det_invT
-- name    : UpperTheory.V.InvT.det_invT
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:51:58.371478+00:00
-- url     : https://prove2.me/theorems/e624b952-fec9-5098-be38-035db9687716
-- title:
--   Inv T: det inv T
-- statement:
--   The Inv T construction uses the det inv T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L30-L32

import Mathlib
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.InvT
variable {R S : Type} [CommRing R] [CommRing S] {a : ℕ}

theorem UpperTheory.V.InvT.det_invT (g : GL (Fin a) R) : GeneralLinearGroup.det (invT a R g) = (GeneralLinearGroup.det g)⁻¹ := by sorry
