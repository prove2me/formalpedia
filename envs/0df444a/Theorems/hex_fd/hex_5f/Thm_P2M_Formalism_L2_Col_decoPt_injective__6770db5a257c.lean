-- Prove2me | Theorems.hex_fd.hex_5f.Thm_P2M_Formalism_L2_Col_decoPt_injective__6770db5a257c
-- name    : P2M_Formalism_L2_Col_decoPt_injective__6770db5a257c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:07.6114+00:00
-- url     : https://prove2.me/theorems/fd5f15f2-0ad2-51f4-beae-b09e6642b352
-- title:
--   P2 M Formalism L2 Col deco Pt injective  6770db5a257c: P2 M Formalism L2 Col deco Pt injective  6770db5a257c
-- statement:
--   The P2 M Formalism L2 Col deco Pt injective  6770db5a257c construction uses the P2 M Formalism L2 Col deco Pt injective  6770db5a257c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AdelicLemmas.lean#L1094-L1095
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AdelicLemmas.lean#L1094-L1095

import Definitions.hex_f9.hex_1c.Def_Formalism_LocalToGlobal_Columns_Adelic
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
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
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))

theorem P2M_Formalism_L2_Col_decoPt_injective__6770db5a257c : Function.Injective (decoPt hc n ST SG) := by sorry

alias «Formalism».«L2».«Col».«decoPt_injective'» := P2M_Formalism_L2_Col_decoPt_injective__6770db5a257c
