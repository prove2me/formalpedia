-- Prove2me | Theorems.hex_df.hex_38.Thm_P2M_Formalism_L2_Fam_ThC_pairing_smul_left__9642ebbc359e
-- name    : P2M_Formalism_L2_Fam_ThC_pairing_smul_left__9642ebbc359e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:04:18.809485+00:00
-- url     : https://prove2.me/theorems/df382bfc-ca4a-5330-be76-28cad8655e11
-- title:
--   P2 M Formalism L2 Fam Th C pairing smul left  9642ebbc359e: P2 M Formalism L2 Fam Th C pairing smul left  9642ebbc359e
-- statement:
--   The P2 M Formalism L2 Fam Th C pairing smul left  9642ebbc359e construction uses the P2 M Formalism L2 Fam Th C pairing smul left  9642ebbc359e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L161-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCP.lean#L161-L168

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}

theorem P2M_Formalism_L2_Fam_ThC_pairing_smul_left__9642ebbc359e (petF : HSp D → ℝ) (A B : HSp D) (ι : B.V →ₗ[D.host.E] A.V)
    (c : ℂ) (φ : afC D A) (F : cuspC D B) : btopC petF A B ι (c • φ) F = star c * btopC petF A B ι φ F := by sorry

alias «Formalism».«L2».«Fam».«ThC».«pairing_smul_left₂» := P2M_Formalism_L2_Fam_ThC_pairing_smul_left__9642ebbc359e
