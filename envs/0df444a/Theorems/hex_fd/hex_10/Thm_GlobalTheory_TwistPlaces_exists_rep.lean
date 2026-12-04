-- Prove2me | Theorems.hex_fd.hex_10.Thm_GlobalTheory_TwistPlaces_exists_rep
-- name    : GlobalTheory.TwistPlaces.exists_rep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:22:00.741489+00:00
-- url     : https://prove2.me/theorems/fd10cdcf-ef68-563e-879b-73af050bc705
-- title:
--   Twist Places: exists rep
-- statement:
--   The Twist Places construction uses the exists rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubOneMemMapOfEq.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubOneMemMapOfEq.lean#L98-L102

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG Formalism.UG.P Formalism.EigenvalueLevelCeiling GlobalTheory.AdeleBaseChange
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwistPlaces
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {L : Type} [Field L]

theorem GlobalTheory.TwistPlaces.exists_rep {P : HeightOneSpectrum (𝓞 E)} (a : (𝓞 E ⧸ P.asIdeal)ˣ) :
    ∃ b : 𝓞 E, Ideal.Quotient.mk P.asIdeal b = a ∧ b ∉ P.asIdeal := by sorry
