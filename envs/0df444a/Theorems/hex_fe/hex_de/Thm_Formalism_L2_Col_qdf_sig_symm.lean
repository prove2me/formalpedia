-- Prove2me | Theorems.hex_fe.hex_de.Thm_Formalism_L2_Col_qdf_sig_symm
-- name    : Formalism.L2.Col.qdf_sig_symm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T17:58:04.890737+00:00
-- url     : https://prove2.me/theorems/fede192e-3db1-5854-a32f-d60f7f6a6f99
-- title:
--   Col: qdf sig symm
-- statement:
--   The Col construction uses the qdf sig symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLift.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLift.lean#L54-L58

import Definitions.hex_41.hex_14.Def_Formalism_LocalToGlobal_Columns_TwQSurj
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_d9.hex_3d.Def_Formalism_LocalToGlobal_Columns_TwQLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP underPl St)
open Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}

theorem Formalism.L2.Col.qdf_sig_symm (q : QLoc hc n Q Θ) (P : Q) (a b : (qv F P.1).adicCompletion F) :
    sigR hc.sig ((qv F P.1).adicCompletion F) ((q.sp P).symm (a, b)) = (q.sp P).symm (b, a) := by sorry
