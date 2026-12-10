-- Prove2me | Theorems.hex_e2.hex_a2.Thm_Formalism_L2_Col_tam_locP_L_same
-- name    : Formalism.L2.Col.tam_locP_L_same
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T20:41:03.072376+00:00
-- url     : https://prove2.me/theorems/e2a28e99-4ff0-5bc6-a604-a675e4029dc7
-- title:
--   Col: tam loc P L same
-- statement:
--   The Col construction uses the tam loc P L same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvB.lean#L34-L42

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

theorem Formalism.L2.Col.tam_locP_L_same {v : HeightOneSpectrum (𝓞 F)} {d d₁ : Deco E n ST SG} (hd : d.Ok) (hd₁ : d₁.Ok)
    (h : Deco.SameOff ST SG v d d₁) (Q : HeightOneSpectrum (𝓞 E)) (hQ : ¬ IsOver v Q) :
    localization₂ Q.asIdeal d.L = localization₂ Q.asIdeal d₁.L := by sorry
