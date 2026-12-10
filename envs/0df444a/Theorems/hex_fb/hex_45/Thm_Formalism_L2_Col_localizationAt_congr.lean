-- Prove2me | Theorems.hex_fb.hex_45.Thm_Formalism_L2_Col_localizationAt_congr
-- name    : Formalism.L2.Col.localizationAt_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T20:40:47.941032+00:00
-- url     : https://prove2.me/theorems/fb45fb77-c6a9-51c1-affb-60e3af972b99
-- title:
--   Col: localization At congr
-- statement:
--   The Col construction uses the localization At congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L45-L46

import Definitions.hex_59.hex_f7.Def_Formalism_LocalToGlobal_Columns_TiedUpDn
import Definitions.hex_13.hex_1b.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneAtT
import Definitions.hex_01.hex_54.Def_Formalism_LocalToGlobal_Columns_TiedMvA
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {F : Type} [Field F] [NumberField F] [Algebra F E]
omit [StarRing E]

theorem Formalism.L2.Col.localizationAt_congr (I : Ideal (𝓞 E)) [I.IsPrime] {A B : Submodule (𝓞 E) (Fin n → E)} (e : A = B) : localization₂ I A = localization₂ I B := by sorry
