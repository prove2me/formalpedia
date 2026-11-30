-- Prove2me | Theorems.hex_fe.hex_28.Thm_GlobalTheory_WeilDeligne_LowTempered_norm_eq_of_mem_absSpace
-- name    : GlobalTheory.WeilDeligne.LowTempered.norm_eq_of_mem_absSpace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:56:52.779595+00:00
-- url     : https://prove2.me/theorems/fe2817c5-a038-597e-bf11-df9c3d748105
-- title:
--   Low Tempered: norm eq of mem abs Space
-- statement:
--   The Low Tempered construction uses the norm eq of mem abs Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestWeightTwistMonodromyFree.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowestWeightTwistMonodromyFree.lean#L10-L18

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_b9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceLeEigenspacePow
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPurePairIffMonodromyFiltration
import Definitions.hex_af.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestWeightTwistMonodromyFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.LowTempered

theorem GlobalTheory.WeilDeligne.LowTempered.norm_eq_of_mem_absSpace {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (r : ℝ) (β : ℂ) (v : V) (hv0 : v ≠ 0)
    (hr : v ∈ absSpace f r) (hβ : f v = β • v) : ‖β‖ = r := by sorry
