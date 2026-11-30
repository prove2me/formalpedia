-- Prove2me | Theorems.hex_e0.hex_bb.Thm_Formalism_UG_P_afsplitI_eval
-- name    : Formalism.UG.P.afsplitI_eval
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:19:39.942646+00:00
-- url     : https://prove2.me/theorems/e0bba6ab-1c51-47ef-8177-9148bdc6f8ec
-- title:
--   P: afsplit I eval
-- statement:
--   The P construction uses the afsplit I eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/AfsplitA.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/AfsplitA.lean#L68-L73

import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_2d.hex_09.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.UG Formalism.UG.P
open Formalism.UG
variable {F : Type} [Field F] [NumberField F]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F

theorem Formalism.UG.P.afsplitI_eval (v : HeightOneSpectrum (𝓞 F)) (a : 𝔸) :
    afsplitI v (a v) = afsplitI v 1 * a := by sorry
