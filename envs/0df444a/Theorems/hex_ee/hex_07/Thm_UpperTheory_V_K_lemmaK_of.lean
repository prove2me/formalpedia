-- Prove2me | Theorems.hex_ee.hex_07.Thm_UpperTheory_V_K_lemmaK_of
-- name    : UpperTheory.V.K.lemmaK_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:08.466479+00:00
-- url     : https://prove2.me/theorems/ee070592-d9cb-5bda-907f-71f3c3c5618f
-- title:
--   K: lemma K of
-- statement:
--   The K construction uses the lemma K of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/Reduction.lean#L86-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/Reduction.lean#L86-L94

import Definitions.hex_37.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_CardRed
import Definitions.hex_8b.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TensCard
import Definitions.hex_96.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ChiTriv
import Definitions.hex_24.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ShaDualCard
import Definitions.hex_11.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ShaZmCard
import Definitions.hex_bd.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_CardH2QuotientLeSha
import Definitions.hex_e3.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_PrimeLe
import Definitions.hex_b4.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumGens
import Definitions.hex_23.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumT
import Definitions.hex_2e.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumFin
import Definitions.hex_68.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Reduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology GlobalTheory.TateLimit
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.K

theorem UpperTheory.V.K.lemmaK_of (hP : GlobalTheory.Published.PoitouTateDuality) (hF : LocalFinitenessK) (hT : LocalTateDualityK) (hK : KBridge)
    (h : ∃ C, TorsBoundPow C) : ∃ CK : ℝ, 0 < CK ∧ LemmaK CK := by sorry
