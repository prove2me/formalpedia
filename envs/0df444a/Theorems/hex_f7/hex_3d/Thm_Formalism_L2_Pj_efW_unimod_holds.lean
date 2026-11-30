-- Prove2me | Theorems.hex_f7.hex_3d.Thm_Formalism_L2_Pj_efW_unimod_holds
-- name    : Formalism.L2.Pj.efW_unimod_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:05:25.599984+00:00
-- url     : https://prove2.me/theorems/f73dc67e-774e-54da-844d-0a11761c51ce
-- title:
--   Pj: ef W unimod holds
-- statement:
--   The Pj construction uses the ef W unimod holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DatProofs.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DatProofs.lean#L21-L22

import Definitions.hex_97.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatumOfRecordSignature
import Definitions.hex_c4.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_SumEmbeddingsEq
import Definitions.hex_16.hex_a1.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatMat
import Definitions.hex_a2.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatTheta
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions ComplexConjugate Matrix Formalism.L2.Pj.DatLin
open scoped TensorProduct
attribute [local instance] Formalism.L2.Pj.instStarDat
attribute [local instance] Classical.propDecidable
attribute [local semireducible] thW

theorem Formalism.L2.Pj.efW_unimod_holds (D : D7) (j : ℕ) (hI : DatInt D j) : Function.Bijective (efW D j hI) := by sorry
