-- Prove2me | Theorems.hex_e4.hex_22.Thm_Formalism_GM_leadingTermLemmas_biHom_sub
-- name    : Formalism.GM.leadingTermLemmas.biHom_sub
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:51:47.280586+00:00
-- url     : https://prove2.me/theorems/e4223f14-53cb-4fa5-92e3-661773b06981
-- title:
--   leading Term Lemmas: bi Hom sub
-- statement:
--   The leading Term Lemmas construction uses the bi Hom sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L168-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L168-L170

import Definitions.hex_e3.hex_21.Def_Formalism_MahlerMeasure_HasOrder
import Definitions.hex_de.hex_c1.Def_Formalism_MahlerMeasure_FinalM
import Definitions.hex_73.hex_c5.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamLead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.leadingTermLemmas
open MvPolynomial Finset Formalism.GM
variable {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] {r : ℕ} {w e : Fin r → σ}

theorem Formalism.GM.leadingTermLemmas.biHom_sub {a b : ℕ} {u v : MvPolynomial σ K} (hu : BiHom w e a b u) (hv : BiHom w e a b v) :
    BiHom w e a b (u - v) := by sorry
