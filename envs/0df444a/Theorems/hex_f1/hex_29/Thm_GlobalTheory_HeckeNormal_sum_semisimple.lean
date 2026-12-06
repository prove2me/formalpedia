-- Prove2me | Theorems.hex_f1.hex_29.Thm_GlobalTheory_HeckeNormal_sum_semisimple
-- name    : GlobalTheory.HeckeNormal.sum_semisimple
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:39:19.878432+00:00
-- url     : https://prove2.me/theorems/f129bff3-381d-5721-8367-83f1f0039afb
-- title:
--   Hecke Normal: sum semisimple
-- statement:
--   The Hecke Normal construction uses the sum semisimple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceDoubleCosetOperatorSemisimpleTypeSpace.lean#L117-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceDoubleCosetOperatorSemisimpleTypeSpace.lean#L117-L156

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_6f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantHermitianWeightForm
import Definitions.hex_3c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPetersson
import Definitions.hex_fd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceDoubleCosetOperatorSemisimpleTypeSpace
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
open GlobalTheory GlobalTheory.HeckeNormal
open GlobalTheory.HeckeStdFacts GlobalTheory.CoefDuty
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L

theorem GlobalTheory.HeckeNormal.sum_semisimple (a : NG.AlgWt L n) (s : SplitPlace L) {α : GAf L n} (hα : TrivOutside {s.v} α)
    {R : Finset (GAf L n)} (h : IsReps s.v α R) (c : ℂ) {f : GAf L n → a.W} (hf : f ∈ sph a s.v) (μ : ℂ)
    (hμ : c • ∑ γ ∈ R, NG.rt L n γ (c • ∑ γ ∈ R, NG.rt L n γ f - μ • f) = μ • (c • ∑ γ ∈ R, NG.rt L n γ f - μ • f)) :
    c • ∑ γ ∈ R, NG.rt L n γ f = μ • f := by sorry
