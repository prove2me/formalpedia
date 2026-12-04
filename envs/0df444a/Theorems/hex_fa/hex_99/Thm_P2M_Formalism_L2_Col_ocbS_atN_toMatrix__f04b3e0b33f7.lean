-- Prove2me | Theorems.hex_fa.hex_99.Thm_P2M_Formalism_L2_Col_ocbS_atN_toMatrix__f04b3e0b33f7
-- name    : P2M_Formalism_L2_Col_ocbS_atN_toMatrix__f04b3e0b33f7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:30:36.646772+00:00
-- url     : https://prove2.me/theorems/fa9986c7-3b63-5a8f-96da-f72aaf062adf
-- title:
--   P2 M Formalism L2 Col ocb S at N to Matrix  f04b3e0b33f7: P2 M Formalism L2 Col ocb S at N to Matrix  f04b3e0b33f7
-- statement:
--   The P2 M Formalism L2 Col ocb S at N to Matrix  f04b3e0b33f7 construction uses the P2 M Formalism L2 Col ocb S at N to Matrix  f04b3e0b33f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L228-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L228-L230

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [CommRing k]

theorem P2M_Formalism_L2_Col_ocbS_atN_toMatrix__f04b3e0b33f7 {a b : ℕ} (f : (Fin a → k) →ₗ[k] (Fin b → k)) (i : Fin b) (j : Fin a) :
    LinearMap.toMatrix' f i j = Loc.atN (f (Loc.eN k a j.1)) i.1 := by sorry

alias «Formalism».«L2».«Col».«ocbS_atN_toMatrix'» := P2M_Formalism_L2_Col_ocbS_atN_toMatrix__f04b3e0b33f7
