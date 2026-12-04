-- Prove2me | Theorems.hex_e4.hex_0a.Thm_Formalism_L2_Forms_trEv_eq
-- name    : Formalism.L2.Forms.trEv_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:04:26.623795+00:00
-- url     : https://prove2.me/theorems/e40a4c00-7354-55fd-8f9c-c7178cda0dff
-- title:
--   Forms: tr Ev eq
-- statement:
--   The Forms construction uses the tr Ev eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrCo.lean#L63-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrCo.lean#L63-L73

import Definitions.hex_6f.hex_88.Def_Formalism_LocalToGlobal_HermitianForms_TiedBr
import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrUnit
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_ec.hex_ab.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCo
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.Forms.trEv_eq (Tf : FormsTied D u) (φ : Fn D u D.R.m) (c : (D.fm u).clsP) (y : Fr D D.R.m le_rfl) :
    trEv Tf c (φ ((D.fm u).til c)) y = Tf.eWz ((D.mem u).P.evz φ) c ((Tf.val D.R.m le_rfl).eY.symm y) := by sorry
