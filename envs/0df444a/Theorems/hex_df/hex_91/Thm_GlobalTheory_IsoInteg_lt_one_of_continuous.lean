-- Prove2me | Theorems.hex_df.hex_91.Thm_GlobalTheory_IsoInteg_lt_one_of_continuous
-- name    : GlobalTheory.IsoInteg.lt_one_of_continuous
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:18:22.528892+00:00
-- url     : https://prove2.me/theorems/df912586-290f-5572-baef-9c0c403d7844
-- title:
--   Iso Integ: lt one of continuous
-- statement:
--   The Iso Integ construction uses the lt one of continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedLeOneIffOfContinuous.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedLeOneIffOfContinuous.lean#L26-L37

import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDEqSumOfAgree
import Definitions.hex_bf.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLeOneIffOfContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.IsoInteg
open ValuativeRel Filter Topology
variable {K K' : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']

theorem GlobalTheory.IsoInteg.lt_one_of_continuous (i : K →+* K') (hi : Continuous i) {x : K} (h : valuation K x < 1) :
    valuation K' (i x) < 1 := by sorry
