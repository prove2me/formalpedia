-- Prove2me | Theorems.hex_e0.hex_6c.Thm_GlobalTheory_DualWeyl_rho_mem_locP
-- name    : GlobalTheory.DualWeyl.rho_mem_locP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:55:42.838529+00:00
-- url     : https://prove2.me/theorems/e06c45bd-7f2f-586f-bb96-86c87ecae61c
-- title:
--   Dual Weyl: rho mem loc P
-- statement:
--   The Dual Weyl construction uses the rho mem loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUnitaryMulTriangular.lean#L723-L732
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsUnitaryMulTriangular.lean#L723-L732

import Mathlib
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPNabStdOfIsBasisAt
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain MeasureTheory
open Formalism.GradedWeylDivisibility (dualWeyl rowAct initMinor lpMinor hw shapeDeg colW initW nuNext ssIdx)
open scoped Matrix ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.DualWeyl
variable {N : ℕ}
open Formalism.L2.DIV (colLat IsBasisAt toK gLat)
open Formalism.HermitianLatticesTheory (localization₂)
variable {K : Type} [Field K] [NumberField K] {la : Fin N → ℕ}

theorem GlobalTheory.DualWeyl.rho_mem_locP (w : HeightOneSpectrum (𝓞 K)) {g : Matrix (Fin N) (Fin N) K} {t : 𝓞 K}
    (ht : t ∈ w.asIdeal.primeCompl) {A : Matrix (Fin N) (Fin N) (𝓞 K)}
    (hA : A.map (algebraMap (𝓞 K) K) = algebraMap (𝓞 K) K t • g) {f : nabla la K}
    (hf : f ∈ localization₂ w.asIdeal (stdLat la K)) : rho la K g f ∈ localization₂ w.asIdeal (stdLat la K) := by sorry
