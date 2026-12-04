-- Prove2me | Theorems.hex_f2.hex_84.Thm_Formalism_L2_Col_gwOf_uniq
-- name    : Formalism.L2.Col.gwOf_uniq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:31:25.281224+00:00
-- url     : https://prove2.me/theorems/f2841fe3-f48b-5791-ace1-f3b844ceaf1a
-- title:
--   Col: gw Of uniq
-- statement:
--   The Col construction uses the gw Of uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlPl.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlPl.lean#L123-L127

import Definitions.hex_d5.hex_75.Def_Formalism_LocalToGlobal_Columns_TiedGlCore
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_e8.hex_3f.Def_Formalism_LocalToGlobal_Columns_TiedGlPl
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
open Formalism.UG Formalism.UG.P Formalism.L2.DIV
open Formalism.L2.Forms (kv redM)
variable {X : Fields} {Pr : Primes X} (hc : Formalism.BasicNotions.CMData X.F X.E) (hPr : Pr.Ok)

theorem Formalism.L2.Col.gwOf_uniq (i : Fin 2) (v : HeightOneSpectrum (𝓞 X.F)) (h : (Pr.g i : 𝓞 X.F) ∈ v.asIdeal) (w' : Pr.vGs)
    (hw' : IsOver v w'.1) : w' = gwOf hc hPr i v h := by sorry
