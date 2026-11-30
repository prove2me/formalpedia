-- Prove2me | Theorems.hex_dd.hex_eb.Thm_P2M_GlobalTheory_LocLanglands_LExtInj_sum_fst_of_lFactors__cbd58cabfdc3
-- name    : P2M_GlobalTheory_LocLanglands_LExtInj_sum_fst_of_lFactors__cbd58cabfdc3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:44:33.081686+00:00
-- url     : https://prove2.me/theorems/ddeb72c2-fd70-5dd7-a91b-1e937c6acb50
-- title:
--   P2 M Global Theory Loc Langlands LExt Inj sum fst of l Factors  cbd58cabfdc3: P2 M Global Theory Loc Langlands LExt Inj sum fst of l Factors  cbd58cabfdc3
-- statement:
--   The P2 M Global Theory Loc Langlands LExt Inj sum fst of l Factors  cbd58cabfdc3 construction uses the P2 M Global Theory Loc Langlands LExt Inj sum fst of l Factors  cbd58cabfdc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLanglandsExtensionInjective.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLanglandsExtensionInjective.lean#L27-L31

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ae.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspLaws
import Definitions.hex_ae.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PermOfWeilDeligneSpecialDecompositionEqStatement
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_ec.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivProdIrrZero
import Definitions.hex_15.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivProdChosenIrrGLPairDegreeZeroStatement
import Definitions.hex_5d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsExtensionInjective
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_39.hex_ab.Thm_GlobalTheory_WeilDeligne_SpSummand_PowZero_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.LExtInj
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_LocLanglands_LExtInj_sum_fst_of_lFactors__cbd58cabfdc3 {𝔪 : Multiset (Segment k)} {c : ℕ} {x : Fin c → IrrGL k} (hx : LFactors 𝔪 x) :
    ∑ a, (x a).1 = (𝔪.map Segment.deg).sum := by sorry

alias «GlobalTheory».«LocLanglands».«LExtInj».«sum_fst_of_lFactors'» := P2M_GlobalTheory_LocLanglands_LExtInj_sum_fst_of_lFactors__cbd58cabfdc3
