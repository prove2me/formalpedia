-- Prove2me | Theorems.hex_f2.hex_5d.Thm_GlobalTheory_CompanionTheory_SecFubini_linP_injective
-- name    : GlobalTheory.CompanionTheory.SecFubini.linP_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:20:55.068508+00:00
-- url     : https://prove2.me/theorems/f25d9b67-f2c8-59d2-8717-81d32bd6dcda
-- title:
--   Sec Fubini: lin P injective
-- statement:
--   The Sec Fubini construction uses the lin P injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionQuotientComplex.lean#L69-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionQuotientComplex.lean#L69-L91

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecFubini
open Ad3.K Ad3.K.LC Ad3.K.LC.C

theorem GlobalTheory.CompanionTheory.SecFubini.linP_injective {H : Matrix (Fin 2) (Fin 2) ℂ} {G : Matrix (Fin 3) (Fin 3) ℂ} {t : ℂ}
    (hH : H.det ≠ 0) (hG : G.det ≠ 0) (ht : t ≠ 0) : Function.Injective (linP H G t) := by sorry
