-- Prove2me | Theorems.hex_e4.hex_ff.Thm_GlobalTheory_BadOnRec_finrank_eq_of_bij
-- name    : GlobalTheory.BadOnRec.finrank_eq_of_bij
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-11T05:17:42.249576+00:00
-- url     : https://prove2.me/theorems/e4ff1395-5168-5cb5-a332-b646f3d113fd
-- title:
--   Bad On Rec: finrank eq of bij
-- statement:
--   The Bad On Rec construction uses the finrank eq of bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankInfRangeAddInfKer.lean#L42-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankInfRangeAddInfKer.lean#L42-L54

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_ef.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLinkOfWeightRowsStatement
import Definitions.hex_e7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadShareSizeBoundsAlongFamilyStatement
import Definitions.hex_ab.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankAtPlacesFromComparison
import Definitions.hex_9c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignAtBasePlaceEqEmbedding
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitEnergyOfCoordinates
import Definitions.hex_04.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankInfRangeAddInfKer
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.ShareOn Formalism.MainNotions.ArithmeticCylinders
open GlobalTheory GlobalTheory.BadOnRec

theorem GlobalTheory.BadOnRec.finrank_eq_of_bij {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) (hf : Function.Bijective f) (p : Submodule K M) (q : Submodule K N) (h : ∀ x, x ∈ p ↔ f x ∈ q) :
    finrank K p = finrank K q := by sorry
